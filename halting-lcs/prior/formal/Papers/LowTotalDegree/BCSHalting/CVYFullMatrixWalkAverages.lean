module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixPoincare
import Mathlib.Tactic

/-! Connect the coordinate-law walk to the actual uniformly averaged matrix
list and prove contraction in the list-averaged squared Frobenius norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkAverages

open Matrix Finset Cslib CVYFullMatrixPoincare PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius

variable {n I K : Type} [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I]
variable [Fintype K] [Nonempty K]
local notation "M" => Matrix n n ℂ

omit [Fintype n] [DecidableEq n] [Nonempty I] in
theorem mean_eq_sum (X : I → M) :
    mean X = ((Fintype.card I : ℝ)⁻¹) • ∑ i, X i := by
  ext a b
  apply Complex.ext
  · simp only [mean, Matrix.of_apply, Fintype.expect_eq_sum_div_card, Matrix.smul_apply,
      Matrix.sum_apply, Complex.smul_re, Complex.re_sum, div_eq_inv_mul,
      smul_eq_mul]
  · simp only [mean, Matrix.of_apply, Fintype.expect_eq_sum_div_card, Matrix.smul_apply,
      Matrix.sum_apply, Complex.smul_im, Complex.im_sum, div_eq_inv_mul,
      smul_eq_mul]

omit [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I] [Nonempty K] in
theorem walk_eq_sum (R : RotationMap I K) (X : I → M) (i : I) :
    walk R X i = ((Fintype.card K : ℝ)⁻¹) • ∑ k, X (R.neighbor i k) := by
  ext a b
  apply Complex.ext
  · simp only [walk, Matrix.of_apply, RotationMap.walk_apply, Fintype.expect_eq_sum_div_card,
      Matrix.smul_apply, Matrix.sum_apply, Complex.smul_re, Complex.re_sum, div_eq_inv_mul,
      smul_eq_mul]
  · simp only [walk, Matrix.of_apply, RotationMap.walk_apply, Fintype.expect_eq_sum_div_card,
      Matrix.smul_apply, Matrix.sum_apply, Complex.smul_im, Complex.im_sum, div_eq_inv_mul,
      smul_eq_mul]

omit [Nonempty I] [Nonempty K] in
theorem walk_sq_contraction (R : RotationMap I K) (X : I → M) :
    (𝔼 i, ‖walk R X i‖ ^ 2) ≤ 𝔼 i, ‖X i‖ ^ 2 := by
  simp only [norm_sq_gram, trace_pair, ← pow_two, walk, Matrix.of_apply,
    expect_add_distrib, Finset.expect_sum_comm]
  exact add_le_add
    (Finset.sum_le_sum fun ab _ => R.expect_walk_sq_le (fun i => (X i ab.1 ab.2).re))
    (Finset.sum_le_sum fun ab _ => R.expect_walk_sq_le (fun i => (X i ab.1 ab.2).im))

end Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkAverages
