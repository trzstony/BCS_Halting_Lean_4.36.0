module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Passing squared local norm budgets through a small aggregate
perturbation, without multiplying by the number of blocks. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CornerSquaredBudget
open Finset
open scoped BigOperators
variable {Y : Type} [Fintype Y]

theorem squared_change (a b e : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (h : ∀ y, |a y - b y| ≤ e y) :
    |(∑ y, a y ^ 2) - (∑ y, b y ^ 2)| ≤
      Real.sqrt (∑ y, (e y) ^ 2) * Real.sqrt (∑ y, (a y + b y) ^ 2) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, e y * (a y + b y) := by
      apply sum_le_sum
      intro y _
      rw [show a y ^ 2 - b y ^ 2 = (a y - b y) * (a y + b y) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (ha y) (hb y))]
      exact mul_le_mul_of_nonneg_right (h y) (add_nonneg (ha y) (hb y))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ e (fun y => a y + b y)

end Papers.LowTotalDegree.BCSHalting.CornerSquaredBudget
