import Reconstruct.PureCert

namespace PtxSem.Symbolic.Reconstruct.FootprintCert

open PtxSem.Semantics Reconstruct.PureCert

/-- Reading the range-fold used by the concrete `bfi` instruction at bit `j`. -/
private theorem testBit_fold_range (bit : Nat → Bool) (w j : Nat) :
    ((List.range w).foldl (fun (acc : Nat) i =>
      if bit i then acc ||| 2 ^ i else acc) 0).testBit j = (decide (j < w) && bit j) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs with hb
    · rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
      grind
    · rw [ih]
      grind

/-- Split the destination around the inserted low bits of `x`, truncating at the word width. -/
theorem bfi_fold_eq (w x y p l : Nat) :
    (List.range w).foldl (fun (acc : Nat) i =>
      if (if p ≤ i ∧ i < p + l then x.testBit (i - p) else y.testBit i)
      then acc ||| 2 ^ i else acc) 0 =
    (2 ^ p * (2 ^ l * (y / 2 ^ (p + l)) + x % 2 ^ l) + y % 2 ^ p) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_fold_range, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases h : j < p
  · simp [h, Nat.not_le_of_lt h]
  · by_cases hl : j < p + l
    · have hlt : j - p < l := by omega
      simp [h, hl, Nat.le_of_not_gt h, hlt]
    · have hge : ¬ j - p < l := by omega
      have heq : j - p - l + (p + l) = j := by omega
      simp [h, hl, hge, Nat.testBit_div_two_pow, heq]

private def mathTerm (op : ZBin) := pureMk2 (.zbin op .int)

/-- Integer terms for the three slices of `bfi`. Literal control operands fold
to constants. Register positions and lengths use their low eight bits. -/
def bfiTerm (w : Width) (a b pos len : SymTerm) : SymTerm :=
  let word := SymTerm.const (2 ^ w.bits)
  let x := mathTerm .emod a word
  let y := mathTerm .emod b word
  let field := fun t => mathTerm .pow (.const 2) (mathTerm .emod t (.const 256))
  let lo := field pos
  let size := field len
  let hi := mathTerm .ediv y (mathTerm .mul lo size)
  let middle := mathTerm .emod x size
  mathTerm .emod (mathTerm .add (mathTerm .mul lo
    (mathTerm .add (mathTerm .mul size hi) middle)) (mathTerm .emod y lo)) word

private theorem mathTerm_eval (env : Var → Option ℤ) (op : ZBin) (x y : SymTerm) :
    (mathTerm op x y).eval env = (do op.evalInt .int (← x.eval env) (← y.eval env)) := by
  rw [mathTerm, pureMk2_eq, SymTerm.eval_mk2_of_not_pbin _ (by simp)]
  rfl

theorem bfiTerm_eval (env : Var → Option ℤ) (w : Width) (a b pos len : SymTerm) :
    (bfiTerm w a b pos len).eval env = (do
      let x := bitsOf w (← a.eval env)
      let y := bitsOf w (← b.eval env)
      let p := bitsOf .w8 (← pos.eval env)
      let l := bitsOf .w8 (← len.eval env)
      return (((List.range w.bits).foldl (fun (acc : Nat) i =>
        if (if p ≤ i ∧ i < p + l then x.testBit (i - p) else y.testBit i)
        then acc ||| 2 ^ i else acc) 0 : Nat) : ℤ) % 2 ^ w.bits) := by
  simp only [bfiTerm, mathTerm_eval, SymTerm.eval, bfi_fold_eq]
  simp only [ZBin.evalInt, ZTy.holds]
  cases a.eval env <;> cases b.eval env <;> cases pos.eval env <;> cases len.eval env <;>
    simp [Int.emod_nonneg _ (by decide : (256 : ℤ) ≠ 0) |>.not_gt]
  simp only [bitsOf, show Width.w8.bits = 8 from rfl]
  push_cast
  have hn (z : ℤ) : 0 ≤ z % 2 ^ w.bits := Int.emod_nonneg _ (by positivity)
  simp [hn, pow_add]

end PtxSem.Symbolic.Reconstruct.FootprintCert
