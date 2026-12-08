import Reconstruct.Numerics.FloatSemantics
import PtxSem.Semantics.Structured.GridStep

/-! Opt-in execution of structured scalar instructions and butterfly collectives.
The scalar fbin, ffma, unary and cvt-to-float cases below round before
writeback. Other instructions delegate to the existing structured step. The caller supplies the finite
binary32 value of an approximate exponential; an unsupported input fails closed. -/
namespace RoundedExecution
open PtxSem.Semantics PtxSem.Symbolic ErrorBound

/-- Candidate finite binary32 exponential. Select the nearest-even result of
ideal 2^x when an integer interval resolves its rounding. The instruction
applies input/output FTZ separately. Positive overflow is outside this callback. -/
def exp2Word (x : ℚ) : Option ℚ := do
  let n := x.den.log2
  guard (n ≤ 149 && 2^n == x.den && x < 128)
  -- Half the smallest subnormal ties to the even zero encoding.
  if x ≤ -150 then return 0
  let whole := x.floor
  -- Euclidean remainder gives x = whole + fraction / x.den even for x < 0.
  let fraction := (x.num % x.den).toNat
  let power : ℚ := (2 : ℚ)^whole
  let scale : ℕ := 2^96
  let mut low := scale
  let mut high := scale
  let mut factorLo := 2*scale
  let mut factorHi := 2*scale
  for j in [:n] do
    factorLo := (factorLo*scale).sqrt
    factorHi := (factorHi*scale).sqrt + 1
    if fraction.testBit (n-1-j) then
      low := low*factorLo/scale
      high := (high*factorHi+scale-1)/scale
  -- Scale the enclosure before rounding, including at the subnormal boundary.
  let round (z : ℕ) : ℚ := Spec.Numerics.FloatFormat.fp32.round (power*z/scale)
  let result := round low
  guard (result == round high && result ≤ Spec.Numerics.FloatFormat.fp32.maxFinite)
  return result

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {m n : ℕ}

def laneStep (ex2 : 𝕜 → Option 𝕜) (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) (i : Fin n) :
    Option (SOutcome 𝕜) := Id.run do
  let st := s.threads i
  let .instr g :: tail := st.cont | return s.step? L i
  unless st.th.status == .running && g.guard.all (·.holds st.th.regs) do return s.step? L i
  let put {w : Width} (d : Reg (.bits w)) (v : Option (Val 𝕜)) : Option (SOutcome 𝕜) :=
    some <| match v with
      | some x => .next ⟨(st.th.set d x).next,tail⟩ s.sh
      | none => .wrong "rounded producer or approximation undefined"
  match g.instr with
  | .ffma mods t d a b c =>
    return put d ((Fn3.ffma mods t).hwEval (st.th.eval a) (st.th.eval b) (st.th.eval c))
  | .cvt irnd mods (.flt t) stp dw sw d a =>
    return put d (hwCvtToFloat irnd mods t stp dw sw (st.th.eval a))
  | .fbin op mods t d a b =>
    unless op.fixed mods do return some (.wrong "unsupported approximate binary operation")
    return put d (hwLanes t mods fun j => do
      let x := FP.flushIn t mods (← FP.elem t j (st.th.eval a))
      let y := FP.flushIn t mods (← FP.elem t j (st.th.eval b))
      let v ← FP.bin op x y
      return if mods.sat then FP.sat v else v)
  | .fun1 .ex2 mods .f32 d a =>
    unless mods.approx do return some (.wrong "expected ex2.approx.f32")
    return put d (hwLanes .f32 mods fun _ => do
      let x := FP.flushIn .f32 mods (← FP.elem .f32 false (st.th.eval a))
      match (x : Option (Option 𝕜)) with
      | none => return (0 : 𝕜)
      | some none => none
      | some (some r) => return (← ex2 r))
  | .fun1 op mods t d a =>
    unless op.fixed mods do return some (.wrong "unsupported approximate unary operation")
    return put d (hwLanes t mods fun j => do FP.un op (FP.flushIn t mods (← FP.elem t j (st.th.eval a))))
  | _ => return s.step? L i

inductive Action (n : ℕ) where
  | lane (i : Fin n)
  | butterfly (i : Fin n)

/-- Each successful action updates a single non-canceled CTA with the shared grid memory. -/
def step (ex2 : 𝕜 → Option 𝕜) (L : Launch 𝕜) (g : SGridConfig 𝕜 m n) (c : Fin m)
    (action : Action n) : Except String (SGridConfig 𝕜 m n) := do
  if (g.ctas c).phase == .canceled then throw "CTA canceled"
  let s := g.cta c
  let launch := L.cta c
  let nextCTA ← match action with
    | .lane i => do
      match laneStep ex2 launch s i with
      | none => throw "lane cannot step"
      | some (.wrong why) => throw why
      | some (.next t sh) => pure ⟨upd s.threads i t,sh⟩
    | .butterfly i => do
      let some ws ← group s.laneState i | throw "collective not ready"
      let some (_,leader) := ws.head? | throw "empty group"
      unless (leader.instr matches .shfl .bfly ..) && !s.early launch ws do throw "butterfly blocked"
      let (ts,sh) ← execWarp launch ws s.sh
      pure ⟨fun j => match ts.lookup j.val with
        | some th => ⟨th,(s.threads j).cont.tail⟩
        | none => s.threads j, sh⟩
  return (g.set c nextCTA).setPhase c .running

def Step (ex2 : 𝕜 → Option 𝕜) (L : Launch 𝕜) (g h : SGridConfig 𝕜 m n) : Prop :=
  ∃ c action, step ex2 L g c action = .ok h

abbrev Reach (ex2 : 𝕜 → Option 𝕜) (L : Launch 𝕜) (g : SGridConfig 𝕜 m n) :=
  Relation.ReflTransGen (Step ex2 L) g

/-- Attach a reachability proof to the next actual state, preserving failures. -/
def advance {ex2 : 𝕜 → Option 𝕜} {L : Launch 𝕜} {g : SGridConfig 𝕜 m n}
    (s : {h // Reach ex2 L g h}) (c : Fin m) (a : Action n) : Except String {h // Reach ex2 L g h} :=
  match eq : step ex2 L s.val c a with
  | .error why => .error why
  | .ok h => .ok ⟨h,s.property.tail ⟨c,a,eq⟩⟩

end RoundedExecution
