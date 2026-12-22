module

public import Papers.LowTotalDegree.BCSHalting.CenterSignRounding
import Mathlib.Tactic

/-! The real coefficient box of a finite weighted center is a convex
ball of two-sided Frobenius contractions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterCoefficientBall

open Matrix CenterSignRounding PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
variable (A : Atoms J n)

theorem form_add (f g : J → ℝ) :
    form A (fun j => f j + g j) = form A f + form A g := by
  simp only [form, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem form_smul (c : ℝ) (f : J → ℝ) :
    form A (fun j => c * f j) = (c : ℂ) • form A f := by
  simp only [form, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

theorem form_left_contraction (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1)
    (X : Matrix n n ℂ) : ‖form A f * X‖ ≤ ‖X‖ := by
  let g j := Real.sqrt (1 - f j * f j)
  have hFG : form A f * form A f + form A g * form A g = 1 := by
    rw [form_mul, form_mul, ← form_add, ← form_one A]
    congr 1
    funext j
    have hj : f j * f j ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg (f j)) (by norm_num : (0 : ℝ) ≤ 1)).2 (hf j)
      rw [sq_abs, one_pow, pow_two] at h
      exact h
    change f j * f j + Real.sqrt (1 - f j * f j) * Real.sqrt (1 - f j * f j) = 1
    rw [Real.mul_self_sqrt (sub_nonneg.mpr hj)]
    ring
  have hSum : ‖form A f * X‖ ^ 2 + ‖form A g * X‖ ^ 2 = ‖X‖ ^ 2 := by
    simp only [norm_sq_gram, Matrix.conjTranspose_mul, (form_hermitian A _).eq,
      ← Complex.add_re, ← Matrix.trace_add]
    have hMat : Xᴴ * form A f * (form A f * X) + Xᴴ * form A g * (form A g * X) =
        Xᴴ * X := by
      calc
        _ = Xᴴ * ((form A f * form A f + form A g * form A g) * X) := by noncomm_ring
        _ = _ := by rw [hFG, one_mul]
    rw [hMat]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hSum, sq_nonneg ‖form A g * X‖])

theorem form_right_contraction (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1)
    (X : Matrix n n ℂ) : ‖X * form A f‖ ≤ ‖X‖ := by
  have h := form_left_contraction A f hf Xᴴ
  rwa [← (form_hermitian A f).eq, ← Matrix.conjTranspose_mul,
    Matrix.frobenius_norm_conjTranspose, Matrix.frobenius_norm_conjTranspose] at h

theorem convex_abs_unit (a b c d : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) : |c * a + d * b| ≤ 1 := by
  calc
    _ ≤ |c * a| + |d * b| := abs_add_le _ _
    _ = c * |a| + d * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ c * 1 + d * 1 := add_le_add (mul_le_mul_of_nonneg_left ha hc)
      (mul_le_mul_of_nonneg_left hb hd)
    _ = _ := by simpa only [mul_one] using hcd

end Papers.LowTotalDegree.BCSHalting.CenterCoefficientBall
