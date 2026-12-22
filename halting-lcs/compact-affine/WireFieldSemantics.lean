import ExplicitCompiler
import CompactAffineCore
import WireMaskBits
import WireSupportBridge
import Mathlib.Tactic

/-! Compare each numeric shift bit and each literal RHS to the affine-field
coefficient evaluated on exactly the same incidences and mask. -/

namespace HaltingLCS.WireFieldSemantics

open ExplicitCompiler
open CompactAffineCore
open WireSupportBridge
open Papers.LowTotalDegree.BCSHalting
open scoped BigOperators

private theorem ofBool_xor (a b : Bool) :
    BaseAffineData.ofBool (a ^^ b) = BaseAffineData.ofBool a + BaseAffineData.ofBool b := by
  cases a <;> cases b <;> decide

private theorem ofBool_and (a b : Bool) :
    BaseAffineData.ofBool (a && b) = BaseAffineData.ofBool a * BaseAffineData.ofBool b := by
  cases a <;> cases b <;> decide

def coefficient (slot j : ℕ) : ZMod 2 :=
  if slot = 2 ∨ j = slot then 1 else 0

/-- The numeric transpose word agrees in each column with multiplication
by the right mask at the uniquely corresponding row of the block
diagonal affine coefficient matrix. -/
theorem wireTranspose_at (inc : List Nat) (s : ℕ)
    (i : Fin inc.length) (j : Fin 2) :
    wireBits (2 * inc.length) (transposeMask inc s) (flatten i j) =
      coefficient (inc[i.val] % 3) j.val * wireBits inc.length s i := by
  change BaseAffineData.ofBool ((transposeMask inc s).testBit (2 * i.val + j.val)) = _
  rw [WireMaskBits.transposeMask_bit _ _ _ _ i.isLt j.isLt, ofBool_and, mul_comm]
  have hb : (inc[i.val] % 3 == 2 || inc[i.val] % 3 == j.val) =
      decide (inc[i.val] % 3 = 2 ∨ j.val = inc[i.val] % 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact or_congr Iff.rfl eq_comm
  rw [hb]
  simp [coefficient, wireBits, BaseAffineData.ofBool]

def offsetCoefficient (base : Array BaseRow) (i : ℕ) : ZMod 2 :=
  if i % 3 = 2 then BaseAffineData.ofBool (base.getD (i / 3) default).rhs else 0

/-- The literal Boolean row right-hand side is the binary dot product of
the selected offset vector with the right mask. -/
theorem offsetParity_field (base : Array BaseRow) (inc : List Nat) (s : ℕ) :
    BaseAffineData.ofBool (offsetParity base inc s) =
      ∑ i : Fin inc.length, offsetCoefficient base inc[i.val] * wireBits inc.length s i := by
  induction inc generalizing s with
  | nil => simp [offsetParity, BaseAffineData.ofBool]
  | cons v vs ih =>
    simp only [offsetParity, List.length_cons, Fin.sum_univ_succ, ofBool_xor]
    congr 1
    · change BaseAffineData.ofBool (s.testBit 0 &&
        (v % 3 == 2) && (base.getD (v / 3) default).rhs) =
          offsetCoefficient base v * BaseAffineData.ofBool (s.testBit 0)
      by_cases h : v % 3 = 2
      · simp [offsetCoefficient, h, ofBool_and, mul_comm]
      · simp [offsetCoefficient, h, BaseAffineData.ofBool]
    · rw [ih (s / 2)]
      apply Finset.sum_congr rfl
      intro i _
      simp [wireBits, Nat.testBit_div_two]

theorem wireRhs_eq_dot (base : Array BaseRow) (inc : List Nat) (s : ℕ) :
    offsetParity base inc s =
      decide ((∑ i : Fin inc.length, offsetCoefficient base inc[i.val] *
        wireBits inc.length s i) ≠ 0) := by
  rw [← offsetParity_field]
  cases offsetParity base inc s <;> decide

end HaltingLCS.WireFieldSemantics

#print axioms HaltingLCS.WireFieldSemantics.wireTranspose_at
#print axioms HaltingLCS.WireFieldSemantics.wireRhs_eq_dot
