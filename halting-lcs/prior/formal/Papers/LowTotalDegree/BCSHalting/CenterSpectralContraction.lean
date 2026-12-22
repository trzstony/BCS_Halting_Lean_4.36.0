module

public import Papers.LowTotalDegree.BCSHalting.CenterMarkovWalk
import Mathlib.Tactic

/-! A real Lipschitz transform of center coefficients contracts the
normalized conjugation defect by its Lipschitz constant. This provides
the spectral-cutoff covariance without introducing C*-algebra axioms. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction

open Matrix CenterSignRounding CenterMarkovWalk PolarCornerError SlofstraSixRows
open scoped BigOperators Matrix.Norms.Frobenius

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n) (U : unitary (Matrix n n ℂ))

def conjugate (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)

theorem overlap_columns (j : J) : ∑ i, overlap A U i j = weight A j := by
  simpa only [overlap_star] using overlap_rows A (star U) j

theorem overlap_difference_sq (f h : J → ℝ) :
    ‖conjugate U (form A f) - form A h‖ ^ 2 =
      ∑ i, ∑ j, overlap A U i j * (h i - f j) ^ 2 := by
  rw [square_difference, conjugate, ← Unitary.coe_star, frobenius_mul_unitary,
    frobenius_unitary_mul, Unitary.coe_star, (form_hermitian A h).eq, trace_form_mul,
    norm_sq_form, norm_sq_form]
  have hInner (i : J) :
      (Matrix.trace (A.p i * ((U : Matrix n n ℂ) * form A f * star (U : Matrix n n ℂ)))).re =
        ∑ j, overlap A U i j * f j := by
    simpa only [Matrix.mul_assoc] using overlap_eval A U f i
  simp only [hInner, Finset.mul_sum]
  have hRow (i : J) :
      ∑ j, overlap A U i j * h i ^ 2 = weight A i * h i ^ 2 := by
    rw [← Finset.sum_mul, overlap_rows]
  have hCol : ∑ i, ∑ j, overlap A U i j * f j ^ 2 = ∑ j, weight A j * f j ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, overlap_columns]
  have hRhs :
      (∑ i, ∑ j, overlap A U i j * (h i - f j) ^ 2) =
        (∑ i, ∑ j, overlap A U i j * h i ^ 2) +
          (∑ i, ∑ j, overlap A U i j * f j ^ 2) -
            2 * (∑ i, ∑ j, h i * (overlap A U i j * f j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hRhs, hCol]
  simp only [hRow, Finset.mul_sum]
  ring

theorem conjugation_lipschitz (f h : J → ℝ) (g : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ‖conjugate U (form A (g ∘ f)) - form A (g ∘ h)‖ ≤
      L * ‖conjugate U (form A f) - form A h‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [mul_pow, overlap_difference_sq, overlap_difference_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (overlap_nonneg A U i j)
  have h := (sq_le_sq₀ (abs_nonneg (g (h i) - g (f j)))
    (mul_nonneg hL (abs_nonneg (h i - f j)))).2 (hLip (h i) (f j))
  rwa [mul_pow, sq_abs, sq_abs] at h

end Papers.LowTotalDegree.BCSHalting.CenterSpectralContraction
