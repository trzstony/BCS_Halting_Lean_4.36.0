module
public import Papers.LowTotalDegree.BCSHalting.WeightedRestrictedBoundary
import Mathlib.Tactic

/-! The correction that replaces exits by holding is small in the
normalized weighted squared norm, uniformly on bounded center coefficients. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HeldWalkError
open Finset WeightedCutBoundary
open scoped BigOperators
variable {J : Type} [Fintype J]

def exitWeight (w : J → J → ℝ) (s : J → Bool) (i : J) : ℝ :=
  ∑ j, if s j = false then w i j else 0

def holding (μ : J → ℝ) (w : J → J → ℝ) (s : J → Bool) (f : J → ℝ) (i : J) : ℝ :=
  if s i = true then (exitWeight w s i / μ i) * f i else 0

theorem exit_nonneg (w : J → J → ℝ) (s : J → Bool) (hw : ∀ i j, 0 ≤ w i j) (i : J) :
    0 ≤ exitWeight w s i := by
  apply sum_nonneg
  intro j _
  split
  · exact hw i j
  · rfl

theorem exit_le (μ : J → ℝ) (w : J → J → ℝ) (s : J → Bool)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = μ i) (i : J) :
    exitWeight w s i ≤ μ i := by
  rw [← hrow i]
  apply sum_le_sum
  intro j _
  split
  · rfl
  · exact hw i j

theorem holding_cost (μ : J → ℝ) (w : J → J → ℝ) (s : J → Bool) (f : J → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j = μ i) (hf : ∀ i, |f i| ≤ 1) :
    (∑ i, μ i * (holding μ w s f i) ^ 2) ≤ boundary w s := by
  have hB : boundary w s = ∑ i, if s i = true then exitWeight w s i else 0 := by
    unfold boundary
    apply sum_congr rfl
    intro i _
    cases s i <;> simp [exitWeight]
  rw [hB]
  apply sum_le_sum
  intro i _
  have h0 := exit_nonneg w s hw i
  have hle := exit_le μ w s hw hrow i
  have hn := h0.trans hle
  by_cases hi : s i = true
  · rw [holding, ite_eq_left hi, ite_eq_left hi]
    by_cases hμ : μ i = 0
    · rw [hμ, zero_mul]
      exact h0
    · have hp : 0 < μ i := lt_of_le_of_ne hn (Ne.symm hμ)
      have ha : exitWeight w s i / μ i ≤ 1 := (div_le_one₀ hp).mpr hle
      have hb : 0 ≤ exitWeight w s i / μ i := div_nonneg h0 hn
      have hnum : ((exitWeight w s i / μ i) * f i) ^ 2 ≤ exitWeight w s i / μ i := by
        have hfm : (f i) ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
        rw [mul_pow]
        have he := mul_le_mul_of_nonneg_left hfm (sq_nonneg (exitWeight w s i / μ i))
        rw [mul_one] at he
        exact he.trans (by nlinarith only [mul_nonneg hb (sub_nonneg.mpr ha)])
      exact (mul_le_mul_of_nonneg_left hnum hn).trans_eq (by field_simp)
  · simp [holding, hi]

end Papers.LowTotalDegree.BCSHalting.HeldWalkError
