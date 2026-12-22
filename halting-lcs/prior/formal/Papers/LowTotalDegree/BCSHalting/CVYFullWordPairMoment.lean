module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkEnergy
public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAmbientSlice
import Mathlib.Tactic

/-! Two independent words from a common label have exactly the squared norm
defect of their conditional matrix average. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWordPairMoment

open Matrix Finset SlofstraSixRows PolarCornerError CVYFullMatrixPoincare
open CVYFullMatrixWalkAverages CVYFullMatrixWalkEnergy CVYFullSpectralAmbientSlice
open scoped BigOperators Matrix.Norms.Frobenius

variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I]
local notation "M" => Matrix n n ℂ
local notation "D" => (Fintype.card n : ℝ)

omit [DecidableEq n] [Nonempty I] in
theorem pair_mean_right (X : M) (Y : I → M) :
    pair X (mean Y) = 𝔼 i, pair X (Y i) := by
  simp only [pair, mean_eq_sum, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, Complex.smul_re, smul_eq_mul, Complex.re_sum, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]

omit [DecidableEq n] [Nonempty I] in
theorem pair_mean_left (X : I → M) (Y : M) :
    pair (mean X) Y = 𝔼 i, pair (X i) Y := by
  rw [pair_symm, pair_mean_right]
  exact Finset.expect_congr rfl fun i _ => pair_symm Y (X i)

theorem unitary_sq (U : unitary M) : ‖(U : M)‖ ^ 2 = D := by
  have h : (U : M)ᴴ * (U : M) = 1 := Unitary.star_mul_self_of_mem U.property
  rw [norm_sq_gram, h, Matrix.trace_one, Complex.natCast_re]

theorem unitary_pair_defect (U V : unitary M) :
    ‖(U : M)ᴴ * (V : M) - 1‖ ^ 2 = 2 * D - 2 * pair (U : M) (V : M) := by
  have h : (U : M) * (U : M)ᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  have hEq : (U : M) * ((U : M)ᴴ * (V : M) - 1) = (V : M) - (U : M) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
  rw [← frobenius_unitary_mul U, hEq, square_difference, unitary_sq U, unitary_sq V]
  unfold pair
  ring

theorem pair_moment (U : I → unitary M) :
    (𝔼 i, 𝔼 j, ‖(U i : M)ᴴ * (U j : M) - 1‖ ^ 2) =
      2 * D - 2 * ‖mean (fun i => (U i : M))‖ ^ 2 := by
  have hPair : (𝔼 i, 𝔼 j, pair (U i : M) (U j : M)) =
      pair (mean (fun i => (U i : M))) (mean (fun i => (U i : M))) := by
    simp_rw [← pair_mean_right]
    exact (pair_mean_left _ _).symm
  simp only [unitary_pair_defect, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  rw [hPair, pair, ← norm_sq_gram]

theorem pair_moment_normalized [Nonempty n] (U : I → unitary M) :
    (𝔼 i, 𝔼 j, normSq ((U i : M)ᴴ * (U j : M) - 1)) =
      2 * (1 - normSq (mean (fun i => (U i : M)))) := by
  simp only [normSq, ← expect_div, pair_moment]
  have hD : D ≠ 0 := by positivity
  field_simp

end Papers.LowTotalDegree.BCSHalting.CVYFullWordPairMoment
