module

public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! The quantitative projection-distance step in ALT Theorem 2.4.
Every threshold in the middle third increases the squared distance
to an arbitrary projection by at most nine. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold

open Matrix Finset ALTHermitianCoarea BaseSpectralLayer BaseSchmidtMismatch
open SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem projection_pos (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) :
    P.PosSemidef := by
  simpa only [hP, hP₂] using Matrix.posSemidef_conjTranspose_mul_self P

theorem complement_projection (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) :
    (1 - P)ᴴ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · simp [hP]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP₂, sub_self,
      sub_zero]

omit [DecidableEq n] in
theorem projection_diag (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) (i : n) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  classical
  have h₁ := (Complex.nonneg_iff.mp ((projection_pos P hP hP₂).diag_nonneg (i := i))).1
  obtain ⟨hQ, hQ₂⟩ := complement_projection P hP hP₂
  have h₂ := (Complex.nonneg_iff.mp ((projection_pos (1 - P) hQ hQ₂).diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h₂
  exact ⟨h₁, sub_nonneg.mp h₂⟩

theorem frobenius_sq_trace (X : Matrix n n ℂ) :
    ‖X‖ ^ 2 = (Matrix.trace (Xᴴ * X)).re := by
  rw [frobenius_eq_sqrt_trace, Real.sq_sqrt]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem diagonal_distance_sq (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P) (v : n → ℝ) :
    ‖weight v - P‖ ^ 2 =
      ∑ i, ((v i) ^ 2 * (1 - (P i i).re) + (1 - v i) ^ 2 * (P i i).re) := by
  have hCross : (Matrix.trace (weight v * P)).re = ∑ i, v i * (P i i).re := by
    simp only [Matrix.trace, Matrix.diag, weight, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hSq : (Matrix.trace (weight v * weight v)).re = ∑ i, (v i) ^ 2 := by
    simp only [weight, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]
  rw [frobenius_sq_trace, Matrix.conjTranspose_sub, weight_hermitian, hP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, hP₂, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.trace_mul_comm P (weight v), hCross, hSq]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem threshold_pointwise (x p s : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1)
    (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 2 / 3) :
    (if s ≤ x then 1 - p else p) ≤ 9 * (x ^ 2*(1 - p) + (1 - x)^2*p) := by
  split
  · rename_i h
    have hx : (1:ℝ)/3 ≤ x := hs₀.trans h
    have hn : 0 ≤ 9 * x ^ 2-1 := by nlinarith [sq_nonneg (x - 1 / 3)]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hP), mul_nonneg (sq_nonneg (1 - x)) hp]
  · rename_i h
    have hx : x < (2:ℝ)/3 := (lt_of_not_ge h).trans_le hs₁
    have hn : 0 ≤ 9 * (1 - x)^2-1 := by nlinarith [sq_nonneg (2 / 3-x)]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hP), mul_nonneg hn hp]

theorem diagonal_threshold_distance (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP₂ : P * P = P)
    (v : n → ℝ) (s : ℝ) (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 2 / 3) :
    ‖BaseSpectralCutEstimate.cut (ALTSpectralCoarea.cut v s) - P‖ ^ 2 ≤
      9 * ‖weight v - P‖ ^ 2 := by
  rw [BaseSpectralCutEstimate.cut, diagonal_distance_sq P hP hP₂,
    diagonal_distance_sq P hP hP₂, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h₀, h₁⟩ := projection_diag P hP hP₂ i
  have h := threshold_pointwise (v i) (P i i).re s h₀ h₁ hs₀ hs₁
  by_cases ht : s ≤ v i <;>
    simpa [ALTSpectralCoarea.cut, BaseSpectralLayer.bit, ht] using h

set_option maxHeartbeats 500000 in
-- Instantiate the Hermitian matrix conjugation equivalence and its unitary norm transport.
theorem spectral_threshold_distance (X P : Matrix n n ℂ) (hX : X.IsHermitian)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (s : ℝ) (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 2 / 3) :
    ‖spectralCut hX s - P‖ ^ 2 ≤ 9 * ‖X - P‖ ^ 2 := by
  let u := hX.eigenvectorUnitary
  let F := basis u
  let Q := F.symm P
  have hPq : F Q = P := F.apply_symm_apply _
  have hQ : Qᴴ = Q := by
    change star (F.symm P) = F.symm P
    rw [← map_star, show star P = P from hP]
  have hQ₂ : Q * Q = Q := by
    change F.symm P * F.symm P = F.symm P
    rw [← map_mul, hP₂]
  have he : X = F (weight hX.eigenvalues) := hX.spectral_theorem
  have hz (A : Matrix n n ℂ) : ‖F A - P‖ = ‖A - Q‖ := by
    rw [← hPq, ← map_sub]
    exact basis_norm u _
  have hL : ‖spectralCut hX s - P‖ =
      ‖BaseSpectralCutEstimate.cut (ALTSpectralCoarea.cut hX.eigenvalues s) - Q‖ :=
    hz _
  have hR : ‖X - P‖ = ‖weight hX.eigenvalues - Q‖ :=
    (congrArg (fun W : Matrix n n ℂ => ‖W - P‖) he).trans (hz (weight hX.eigenvalues))
  rw [hL, hR]
  exact diagonal_threshold_distance Q hQ hQ₂ hX.eigenvalues s hs₀ hs₁

end Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
