module

public import Papers.LowTotalDegree.BCSHalting.SlofstraSixRows
import Mathlib.Tactic

/-! Evaluating two nearby unitary words by conjugation on a contraction
costs at most twice their normalized Hilbert–Schmidt distance. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError

open Matrix SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem left_contraction (X A : Matrix n n ℂ) (hX : (1 - Xᴴ * X).PosSemidef) :
    ‖X * A‖ ≤ ‖A‖ := by
  have hp := hX.conjTranspose_mul_mul_same A
  have ht : 0 ≤ (Matrix.trace (Aᴴ * (1 - Xᴴ * X) * A)).re :=
    (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have he : Aᴴ * (1 - Xᴴ * X) * A = Aᴴ * A - (X * A)ᴴ * (X * A) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.conjTranspose_mul, mul_assoc]
  rw [he, Matrix.trace_sub, Complex.sub_re] at ht
  rw [frobenius_eq_sqrt_trace, frobenius_eq_sqrt_trace A]
  exact Real.sqrt_le_sqrt (sub_nonneg.mp ht)

theorem right_contraction (X A : Matrix n n ℂ) (hX : (1 - X * Xᴴ).PosSemidef) :
    ‖A * X‖ ≤ ‖A‖ := by
  have hh : (1 - (Xᴴ)ᴴ * Xᴴ).PosSemidef := by simpa only [Matrix.conjTranspose_conjTranspose]
  have h := left_contraction Xᴴ Aᴴ hh
  rwa [← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose,
    Matrix.frobenius_norm_conjTranspose] at h

theorem conjugation_error (X : Matrix n n ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (U V : unitary (Matrix n n ℂ)) :
    ‖(U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ -
      (V : Matrix n n ℂ) * X * (V : Matrix n n ℂ)ᴴ‖ /
      Real.sqrt (Fintype.card n : ℝ) ≤ 2 * hsDistance U V := by
  let U₀ : Matrix n n ℂ := U
  let V₀ : Matrix n n ℂ := V
  have he : U₀ * X * U₀ᴴ - V₀ * X * V₀ᴴ =
      (U₀ - V₀) * X * U₀ᴴ + V₀ * (X * (U₀ᴴ - V₀ᴴ)) := by noncomm_ring
  have hU : ‖(U₀ - V₀) * X * U₀ᴴ‖ = ‖(U₀ - V₀) * X‖ :=
    frobenius_mul_unitary (star U) _
  have hV : ‖V₀ * (X * (U₀ᴴ - V₀ᴴ))‖ = ‖X * (U₀ᴴ - V₀ᴴ)‖ :=
    frobenius_unitary_mul V _
  have hh : ‖U₀ᴴ - V₀ᴴ‖ = ‖U₀ - V₀‖ := by
    rw [← Matrix.conjTranspose_sub, Matrix.frobenius_norm_conjTranspose]
  change ‖U₀ * X * U₀ᴴ - V₀ * X * V₀ᴴ‖ / _ ≤ _
  rw [he, hsDistance, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (norm_add_le _ _).trans (by
    rw [hU, hV, two_mul]
    exact add_le_add (right_contraction X (U₀ - V₀) hr)
      ((left_contraction X (U₀ᴴ - V₀ᴴ) hl).trans_eq hh))

/-- Equality tests are written as a relator of the free group. -/
theorem conjugation_error_of_test (X : Matrix n n ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (U V : unitary (Matrix n n ℂ)) {ε : ℝ} (htest : hsDistance (U * V⁻¹) 1 ≤ ε) :
    ‖(U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ -
      (V : Matrix n n ℂ) * X * (V : Matrix n n ℂ)ᴴ‖ /
      Real.sqrt (Fintype.card n : ℝ) ≤ 2 * ε := by
  have hd := hsDistance_right V⁻¹ U V
  rw [mul_inv_cancel] at hd
  exact (conjugation_error X hl hr U V).trans
    (mul_le_mul_of_nonneg_left (hd.symm ▸ htest) (by norm_num))

end Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
