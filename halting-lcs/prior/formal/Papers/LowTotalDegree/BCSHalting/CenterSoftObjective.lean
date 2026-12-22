module

public import Papers.LowTotalDegree.BCSHalting.CenterSoftSign
public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! Pointwise and finite-center optimality of the one-sided majority
cutoff. Arbitrarily small positive slopes lose at most 4/k in normalized
correlation, including at the tie x=0. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSoftObjective

open Matrix CenterSignRounding CenterSoftSign
open scoped BigOperators Matrix.Norms.Frobenius

theorem scalar_gain {k : ℝ} (hk : 0 < k) (x y : ℝ) (hy : |y| ≤ 1) :
    x * y ≤ x * soft k x + 4 / k := by
  have hCompetitor : x * y ≤ |x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (abs_nonneg x)
  by_cases hx : 0 ≤ x
  · rw [soft_one_of_nonneg hk.le hx, mul_one]
    have hi : 0 ≤ (4 : ℝ) / k := by positivity
    rw [abs_of_nonneg hx] at hCompetitor
    linarith
  by_cases hsmall : k * x ≤ -2
  · rw [soft_neg_one_of_mul_le hsmall, mul_neg_one]
    have hi : 0 ≤ (4 : ℝ) / k := by positivity
    rw [abs_of_neg (lt_of_not_ge hx)] at hCompetitor
    linarith
  · have hBounded : |x| ≤ 2 / k := by
      rw [abs_of_neg (lt_of_not_ge hx), le_div_iff₀ hk]
      linarith only [le_of_not_ge hsmall]
    have hAbs : |x * soft k x| ≤ |x| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (soft_abs k x) (abs_nonneg x)
    have hl := (abs_le.mp hAbs).1
    linarith only [hCompetitor, hBounded, hl, show (4 : ℝ) / k = (2 : ℝ) / k + 2 / k by ring]

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)

theorem center_weights_total : ∑ j, weight A j = Fintype.card n := by
  have h := trace_form A (fun _ => 1)
  rw [form_one, Matrix.trace_one, Complex.natCast_re] at h
  simpa only [mul_one] using h.symm

theorem finite_gain {k : ℝ} (hk : 0 < k) (f g : J → ℝ) (hg : ∀ j, |g j| ≤ 1) :
    (Matrix.trace (form A (fun j => g j) * form A f)).re ≤
      (Matrix.trace (form A (fun j => soft k (f j)) * form A f)).re +
        (4 / k) * Fintype.card n := by
  rw [form_mul, form_mul, trace_form, trace_form, ← center_weights_total A, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hj := mul_le_mul_of_nonneg_left (scalar_gain hk (f j) (g j) (hg j)) (weight_nonneg A j)
  nlinarith only [hj]

end Papers.LowTotalDegree.BCSHalting.CenterSoftObjective
