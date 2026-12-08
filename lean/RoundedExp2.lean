import Reconstruct.Numerics.InfReplay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Certified enclosures for the opt-in binary32 exponential. For a normalized
fraction k/2^n, adding the high bit takes the square root of the previous
value or twice that value. Each integer square root loses at most one scale
unit. -/
namespace RoundedExecution.Adaptive
open Spec.Numerics

def lower (scale : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => scale
  | n+1, k =>
    let a := if k < 2^n then 1 else 2
    (a * scale * lower scale n (k % 2^n)).sqrt

/-- Normalized true fractional power enclosed by the integer loop. -/
noncomputable def fractionValue (n k : ℕ) : ℝ := (2 : ℝ)^((k:ℝ)/2^n)

private theorem frac_square (n k : ℕ) (hk : k < 2^(n+1)) :
    fractionValue (n+1) k ^ 2 = (if k < 2^n then 1 else 2 : ℕ) * fractionValue n (k % 2^n) := by
  have pos : (0 : ℝ) < 2^n := by positivity
  have sq : fractionValue (n+1) k ^ 2 = (2:ℝ)^((k:ℝ)/2^n) := by
    unfold fractionValue
    rw [← Real.rpow_natCast (n := 2),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  rw [sq]
  by_cases less : k < 2^n
  · simp [less,Nat.mod_eq_of_lt less,fractionValue]
  · have hl := Nat.le_of_not_lt less
    have rem : k % 2^n = k - 2^n := by
      rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt]
      rw [pow_succ] at hk
      omega
    have e : (k:ℝ)/2^n = 1 + ((k % 2^n : ℕ):ℝ)/2^n := by
      rw [rem,Nat.cast_sub hl]; push_cast; field_simp; ring
    rw [e,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    simp [less,fractionValue]

/-- The exact scaled value lies between the integer result and that result
plus n scale units. The bound also holds for a subnormal final result. -/
theorem lower_spec (s n k : ℕ) (hk : k < 2^n) :
    s ≤ lower s n k ∧ (lower s n k : ℝ) ≤ s * fractionValue n k ∧
      (s:ℝ) * fractionValue n k ≤ (lower s n k : ℝ) + n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this,fractionValue,lower]
  | succ n ih =>
    let a : ℕ := if k < 2^n then 1 else 2
    let l := lower s n (k % 2^n)
    let v := (a*s*l).sqrt
    have ha : 1 ≤ a ∧ a ≤ 2 := by dsimp [a]; split <;> decide
    obtain ⟨hs,lo,hi⟩ := ih (k % 2^n) (Nat.mod_lt _ (by positivity))
    change s ≤ l at hs
    change (l:ℝ) ≤ _ at lo
    change _ ≤ (l:ℝ) + n at hi
    have hv : s ≤ v := Nat.le_sqrt.mpr (by
      calc s*s ≤ s*l := Nat.mul_le_mul_left _ hs
           _ ≤ a*s*l := by simpa using Nat.mul_le_mul_right l (Nat.mul_le_mul_right s ha.1))
    have floorLo := Nat.sqrt_le (a*s*l)
    have floorHi := Nat.lt_succ_sqrt (a*s*l)
    change v*v ≤ _ at floorLo
    change _ < (v+1)*(v+1) at floorHi
    have fl : (v:ℝ)*v ≤ (a:ℝ)*s*l := by exact_mod_cast floorLo
    have fh : (a:ℝ)*s*l < ((v:ℝ)+1)*(v+1) := by exact_mod_cast floorHi
    have sq : ((s:ℝ)*fractionValue (n+1) k)^2 = ((a:ℝ)*s)*((s:ℝ)*fractionValue n (k % 2^n)) := by
      rw [mul_pow,frac_square n k hk]; change (s:ℝ)^2 * ((a:ℝ)*_) = _; ring
    have mono₁ := mul_le_mul_of_nonneg_left lo (show 0 ≤ (a:ℝ)*s by positivity)
    have mono₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ (a:ℝ)*s by positivity)
    have vs : (s:ℝ) ≤ v := by exact_mod_cast hv
    have aa : (a:ℝ) ≤ 2 := by exact_mod_cast ha.2
    have slack := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right aa (Nat.cast_nonneg (α:=ℝ) s)).trans (mul_le_mul_of_nonneg_left vs (by norm_num : (0:ℝ) ≤ 2))) (Nat.cast_nonneg (α:=ℝ) n)
    have pos : 0 ≤ (s:ℝ)*fractionValue (n+1) k := by unfold fractionValue; positivity
    change s ≤ v ∧ (v:ℝ) ≤ _ ∧ _ ≤ (v:ℝ) + ↑(n+1)
    refine ⟨hv,?_,?_⟩
    · apply (sq_le_sq₀ (Nat.cast_nonneg _) pos).mp
      nlinarith only [fl,sq,mono₁]
    · push_cast
      apply (sq_le_sq₀ pos (by positivity)).mp
      nlinarith only [fh,sq,mono₂,slack,sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

private theorem frac_not_rat (n k : ℕ) (h₀ : 0 < k) (hk : k < 2^n) (q : ℚ) :
    fractionValue n k ≠ (q : ℝ) := by
  intro eq
  have root : (q:ℝ)^(2^n : ℕ) = (2:ℝ)^k := by
    rw [← eq,fractionValue,← Real.rpow_natCast (n := 2^n),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  have rat : q^(2^n : ℕ) = (2:ℚ)^k := by
    apply Rat.cast_injective (α:=ℝ)
    simpa only [Rat.cast_pow,Rat.cast_ofNat] using root
  have val := congrArg (padicValRat 2) rat
  have two : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.pow,padicValRat.pow,two,mul_one] at val
  have d : (0:ℤ) < ↑(2^n : ℕ) := by positivity
  have kk : (k:ℤ) < ↑(2^n : ℕ) := by exact_mod_cast hk
  by_cases h : 1 ≤ padicValRat 2 q
  · have := mul_le_mul_of_nonneg_left h d.le
    omega
  · have := mul_nonpos_of_nonneg_of_nonpos d.le (show padicValRat 2 q ≤ 0 by omega)
    omega

/-- Strict half-unit bounds identify the nearest integer independently of tie parity. -/
private theorem round_cell (m : ℤ) {z : ℝ}
    (lo : (m:ℝ) - 1/2 < z) (hi : z < (m:ℝ) + 1/2) : roundEven z = m := by
  by_cases hm : (m:ℝ) ≤ z
  · have f : ⌊z⌋ = m := Int.floor_eq_iff.mpr ⟨hm,by linarith⟩
    simp only [roundEven,f,ite_eq_left (show z-(m:ℝ) < 1/2 by linarith)]
  · have f : ⌊z⌋ = m-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have above : (1/2:ℝ) < z-((m:ℝ)-1) := by linarith
    simp only [roundEven,f,Int.cast_sub,Int.cast_one,ite_eq_right (not_lt.mpr above.le),ite_eq_left above,sub_add_cancel]

/-- Integer significand enclosed by both outward bounds; none requests more
precision. weight is the binade's power of two in units of one output ULP. -/
def attempt (s n k : ℕ) (weight : ℚ) : Option ℤ :=
  let l := lower s n k
  let lo : ℚ := weight*l/s
  let hi : ℚ := weight*(l+n)/s
  let m := ⌊lo+1/2⌋
  if (m:ℚ)-1/2 < lo ∧ hi < (m:ℚ)+1/2 then some m else none

private theorem enclosure (s n k : ℕ) (hs : 0 < s) (hk : k < 2^n)
    (w : ℚ) (hw : 0 < w) :
    (w:ℝ)*lower s n k/s ≤ (w:ℝ)*fractionValue n k ∧
    (w:ℝ)*fractionValue n k ≤ (w:ℝ)*(lower s n k+n)/s := by
  obtain ⟨_,hl,hh⟩ := lower_spec s n k hk
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have wp : (0:ℝ) < w := by exact_mod_cast hw
  constructor
  · apply (div_le_iff₀ sp).mpr
    linarith only [mul_le_mul_of_nonneg_left hl wp.le]
  · apply (le_div_iff₀ sp).mpr
    linarith only [mul_le_mul_of_nonneg_left hh wp.le]

theorem attempt_sound {s n k : ℕ} {w : ℚ} {m : ℤ} (hs : 0 < s)
    (hk : k < 2^n) (hw : 0 < w) (ok : attempt s n k w = some m) :
    roundEven ((w:ℝ)*fractionValue n k) = m := by
  dsimp only [attempt] at ok
  split at ok <;> try contradiction
  rename_i good
  obtain ⟨a,b⟩ := good
  rw [Option.some.inj ok] at a b
  obtain ⟨lo,hi⟩ := enclosure s n k hs hk w hw
  apply round_cell m
  · have ar := (Rat.cast_lt (K:=ℝ)).mpr a
    push_cast at ar
    exact ar.trans_le lo
  · have br := (Rat.cast_lt (K:=ℝ)).mpr b
    push_cast at br
    exact hi.trans_lt br

def scaleAt (retry : ℕ) : ℕ := 2^(96*2^retry)

private theorem attempt_exists (n k : ℕ) (hk₀ : 0 < k) (hk : k < 2^n)
    (w : ℚ) (hw : 0 < w) : ∃ j, (attempt (scaleAt j) n k w).isSome := by
  let y := (w:ℝ)*fractionValue n k
  let m := ⌊y+1/2⌋
  have notTie : y ≠ (m:ℝ)-1/2 := by
    intro eq
    apply frac_not_rat n k hk₀ hk (((m:ℚ)-1/2)/w)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hw.ne' : (w:ℝ) ≠ 0)).mpr
    simpa [y,mul_comm] using eq
  have ml : (m:ℝ)-1/2 < y := by
    have := Int.floor_le (y+1/2)
    change (m:ℝ) ≤ _ at this
    exact lt_of_le_of_ne (by linarith) notTie.symm
  have mh : y < (m:ℝ)+1/2 := by
    have h := Int.lt_floor_add_one (y+1/2)
    change _ < (m:ℝ)+1 at h
    linarith
  let ε := min (y-((m:ℝ)-1/2)) ((m:ℝ)+1/2-y)
  have ep : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨j,hj⟩ := exists_nat_gt ((w:ℝ)*n/ε)
  let s := scaleAt j
  have sj : j ≤ s := calc
    j ≤ 2^j := (Nat.lt_two_pow_self).le
    _ ≤ 2^(96*2^j) := Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)
  have sp : (0:ℝ) < s := by dsimp [s,scaleAt]; positivity
  have wide : (w:ℝ)*n/s < ε := (div_lt_iff₀ sp).mpr (by
    have jj : (j:ℝ) ≤ s := by exact_mod_cast sj
    exact (by simpa [mul_comm] using (div_lt_iff₀ ep).mp (hj.trans_le jj)))
  obtain ⟨lo,hi⟩ := enclosure s n k (by exact_mod_cast sp) hk w hw
  change _ ≤ y at lo
  change y ≤ _ at hi
  have width : (w:ℝ)*(lower s n k+n)/s - (w:ℝ)*lower s n k/s = (w:ℝ)*n/s := by ring
  have l : (m:ℝ)-1/2 < (w:ℝ)*lower s n k/s := by linarith [min_le_left (y-((m:ℝ)-1/2)) ((m:ℝ)+1/2-y)]
  have h : (w:ℝ)*(lower s n k+n)/s < (m:ℝ)+1/2 := by linarith [min_le_right (y-((m:ℝ)-1/2)) ((m:ℝ)+1/2-y)]
  have lq : (m:ℚ)-1/2 < w*lower s n k/s := by apply (Rat.cast_lt (K:=ℝ)).mp; push_cast; exact l
  have hq : w*(lower s n k+n)/s < (m:ℚ)+1/2 := by apply (Rat.cast_lt (K:=ℝ)).mp; push_cast; exact h
  have uq : w*lower s n k/s < (m:ℚ)+1/2 := by
    apply (Rat.cast_lt (K:=ℝ)).mp; push_cast; exact lo.trans_lt mh
  have fl : ⌊w*lower s n k/s+1/2⌋ = m := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  refine ⟨j,?_⟩
  change (attempt s n k w).isSome = true
  simp only [attempt,fl,ite_eq_left (And.intro lq hq),Option.isSome_some]

private theorem roundEven_rat (q : ℚ) : roundEven (q:ℝ) = roundEven q := by
  have fl : ⌊(q:ℝ)⌋ = ⌊q⌋ := Int.floor_eq_iff.mpr (by
    constructor
    · exact_mod_cast Int.floor_le q
    · exact_mod_cast Int.lt_floor_add_one q)
  unfold roundEven
  simp only [fl]
  have l : ((q:ℝ)-⌊q⌋ < 1/2) ↔ q-⌊q⌋ < 1/2 := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (p:=q-⌊q⌋) (q:=1/2) (K:=ℝ))
  have h : ((1/2:ℝ) < q-⌊q⌋) ↔ 1/2 < q-⌊q⌋ := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (p:=1/2) (q:=q-⌊q⌋) (K:=ℝ))
  simp only [l,h]

/-- The decidable least successful retry is executable. Its existence proof
is erased. A replay with a precision budget may call attempt separately. -/
def significand (n k : ℕ) (hk : k < 2^n) (w : ℚ) (hw : 0 < w) : ℤ :=
  if nz : k = 0 then roundEven w else
    let stop := attempt_exists n k (Nat.zero_lt_of_ne_zero nz) hk w hw
    (attempt (scaleAt (Nat.find stop)) n k w).get (Nat.find_spec stop)

theorem significand_spec (n k : ℕ) (hk : k < 2^n) (w : ℚ) (hw : 0 < w) :
    significand n k hk w hw = roundEven ((w:ℝ)*fractionValue n k) := by
  unfold significand
  split
  · subst k; simp [fractionValue,roundEven_rat]
  · exact (attempt_sound (hs:=by unfold scaleAt; positivity) hk hw (Option.some_get _).symm).symm

private def remNat (x : ℚ) := (x.num % x.den).toNat

private theorem rem_lt (x : ℚ) : remNat x < x.den := by
  have p : (0:ℤ) < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have a := Int.emod_lt_of_pos x.num p
  have b := Int.emod_nonneg x.num p.ne'
  unfold remNat
  omega

private theorem split_exponent (x : ℚ) {n : ℕ} (hd : x.den = 2^n) :
    (2:ℝ)^(x:ℝ) = (2:ℝ)^x.floor * fractionValue n (remNat x) := by
  have dp : (0:ℤ) < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have pos := Int.emod_nonneg x.num dp.ne'
  have decomp := Int.emod_add_mul_ediv x.num (x.den:ℤ)
  have relation : x = (x.floor : ℚ) + (remNat x : ℚ)/x.den := by
    conv_lhs => rw [← x.num_div_den]
    have castRem : (remNat x : ℚ) = ((x.num % (x.den:ℤ) : ℤ) : ℚ) := by
      unfold remNat; rw [← Int.cast_natCast (R:=ℚ),Int.toNat_of_nonneg pos]
    rw [Rat.floor_def,castRem]
    field_simp [x.den_nz]
    exact_mod_cast (by linarith only [decomp] : x.num = x.den * (x.num / (x.den:ℤ)) + x.num % x.den)
  have realSplit := congrArg (fun z : ℚ => (z:ℝ)) relation
  push_cast at realSplit
  rw [hd] at realSplit
  push_cast at realSplit
  rw [realSplit,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_intCast,fractionValue]

private def unit (e : ℤ) : ℚ := 2^(max e (-126) - 23)
private def weight (e : ℤ) : ℚ := (2:ℚ)^e / unit e

private theorem weight_pos (e : ℤ) : 0 < weight e := by unfold weight unit; positivity

def rounded (x : ℚ) (n : ℕ) (hd : x.den = 2^n) : ℚ :=
  let m := significand n (remNat x) (hd ▸ rem_lt x) (weight x.floor) (weight_pos _)
  unit x.floor * m

private theorem floor_binade (x : ℚ) :
    Int.log 2 ((2:ℝ)^(x:ℝ)) = x.floor := by
  let y := (2:ℝ)^(x:ℝ)
  have positive : 0 < y := by dsimp [y]; positivity
  have l : (2:ℝ)^x.floor ≤ y := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Int.floor_le x)
  have h : y < (2:ℝ)^(x.floor+1) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast Int.lt_floor_add_one x)
  have hl := Int.zpow_log_le_self (b:=2) (by decide) positive
  have hu := Int.lt_zpow_succ_log_self (b:=2) (by decide) y
  norm_num only [Nat.cast_ofNat] at hl hu
  have one : (1:ℝ) < 2 := by norm_num
  have a := (zpow_lt_zpow_iff_right₀ one).mp (hl.trans_lt h)
  have b := (zpow_lt_zpow_iff_right₀ one).mp (l.trans_lt hu)
  change Int.log 2 y = x.floor
  omega

theorem rounded_spec (x : ℚ) (n : ℕ) (hd : x.den = 2^n) :
    (rounded x n hd : ℝ) = FloatFormat.fp32.round ((2:ℝ)^(x:ℝ)) := by
  have pos : 0 < (2:ℝ)^(x:ℝ) := by positivity
  have ul : ulp 24 (-126) ((2:ℝ)^(x:ℝ)) = (unit x.floor : ℝ) := by
    simp [ulp,abs_of_pos pos,floor_binade,unit]
  unfold rounded
  push_cast
  change _ = ulp 24 (-126) _ * (roundEven (_ / ulp 24 (-126) _) : ℝ)
  rw [ul,significand_spec,split_exponent x hd]
  have units : (weight x.floor : ℝ) * fractionValue n (remNat x) =
      (2:ℝ)^x.floor * fractionValue n (remNat x) / (unit x.floor : ℝ) := by
    unfold weight; push_cast; ring
  rw [units]

open PtxSem.Symbolic.Reconstruct.Numerics

/-- The finite callback uses the candidate's original admissible input format.
Output overflow remains explicit; underflow is short-circuited before computing
a possibly enormous power of two. -/
def exp2Word (x : ℚ) : Option ℚ :=
  if hd : x.den = 2^x.den.log2 then
    if x.den.log2 ≤ 149 ∧ x < 128 then
      if x ≤ -150 then some 0 else
        let y := rounded x x.den.log2 hd
        if y ≤ FloatFormat.fp32.maxFinite then some y else none
    else none
  else none

private theorem tiny_round {x : ℚ} (h : x ≤ -150) :
    FloatFormat.fp32.round ((2:ℝ)^(x:ℝ)) = 0 := by
  have tie := rounded_spec (-150) 0 (by decide)
  have zero : rounded (-150) 0 (by decide) = 0 := by decide +kernel
  rw [zero,Rat.cast_zero] at tie
  have le : (2:ℝ)^(x:ℝ) ≤ (2:ℝ)^(((-150:ℚ):ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Rat.cast_le (K:=ℝ)).mpr h)
  have bound : FloatFormat.fp32.round ((2:ℝ)^(x:ℝ)) ≤
      FloatFormat.fp32.round ((2:ℝ)^(((-150:ℚ):ℝ))) :=
    roundTo_mono (p:=FloatFormat.fp32.p) (by decide) FloatFormat.fp32.emin le
  rw [← tie] at bound
  exact le_antisymm bound (roundTo_nonneg _ _ (by positivity))

/-- Every returned finite value agrees with nearest-even binary32 of ideal
2^x. The instruction's input and output FTZ are performed by laneStep. -/
theorem exp2Word_sound {x y : ℚ} (run : exp2Word x = some y) :
    (y:ℝ) = FloatFormat.fp32.round ((2:ℝ)^(x:ℝ)) := by
  unfold exp2Word at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run
  · cases run; simpa using (tiny_round ‹_›).symm
  · dsimp only at run
    split at run <;> try contradiction
    cases run
    exact rounded_spec _ _ _

/-- Total on the entire finite input domain established by the row range
proof. Includes dyadics finer than representable binary32 inputs. -/
theorem exp2Word_total {x : ℚ} (hd : 2^x.den.log2 = x.den) (hn : x.den.log2 ≤ 149)
    (hx : x ≤ 126) : ∃ y, exp2Word x = some y ∧
      (y:ℝ) = FloatFormat.fp32.round ((2:ℝ)^(x:ℝ)) := by
  have smaller : x < 128 := by linarith
  by_cases tiny : x ≤ -150
  · refine ⟨0,?_,?_⟩
    · simp only [exp2Word,dite_eq_left hd.symm,ite_eq_left (And.intro hn smaller),ite_eq_left tiny]
    · rw [tiny_round tiny,Rat.cast_zero]
  let y := rounded x x.den.log2 hd.symm
  have eq := rounded_spec x x.den.log2 hd.symm
  have upper : y ≤ FloatFormat.fp32.maxFinite := by
    apply (Rat.cast_le (K:=ℝ)).mp
    change (rounded x x.den.log2 hd.symm : ℝ) ≤ _
    rw [eq]
    have le : (2:ℝ)^(x:ℝ) ≤ (2:ℝ)^(((126:ℚ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Rat.cast_le (K:=ℝ)).mpr hx)
    apply (roundTo_mono (p:=24) (by decide) (-126) le).trans
    change FloatFormat.fp32.round _ ≤ _
    rw [← rounded_spec (126:ℚ) 0 (by decide)]
    apply (Rat.cast_le (K:=ℝ)).mpr
    decide +kernel
  refine ⟨y,?_,eq⟩
  simp only [exp2Word,dite_eq_left hd.symm,ite_eq_left (And.intro hn smaller),ite_eq_right tiny]
  exact ite_eq_left upper

end RoundedExecution.Adaptive
