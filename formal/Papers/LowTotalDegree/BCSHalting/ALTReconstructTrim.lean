module
public import Papers.LowTotalDegree.BCSHalting.ALTCornerGapFrame
public import Papers.LowTotalDegree.BCSHalting.PolarCornerError
import Mathlib.Tactic

/-! The last reconstruction error is the retained-rectangle operator
error plus the two discarded trace masses. No factor counts blocks. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTReconstructTrim

open Matrix Round EffectiveConjugationError PolarCornerError ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

theorem norm_sq_proj (P : M) (hP : IsProj P) : ‖P‖ ^ 2 = P.trace.re := by
  rw [norm_sq_gram, hP.1, hP.2]

theorem sq_add_orthogonal (X Y : M) (h : Yᴴ * X = 0) :
    ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have he := square_difference X (-Y)
  simpa only [sub_neg_eq_add, norm_neg, Matrix.conjTranspose_neg, Matrix.neg_mul, h,
    neg_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero] using he

theorem compress_error_squared (P : M) (hP : IsProj P) (X : M)
    (hXl : (1 - Xᴴ * X).PosSemidef) (hXr : (1 - X * Xᴴ).PosSemidef) :
    ‖X - P * X * P‖ ^ 2 ≤ 2 * (1 - P).trace.re := by
  let Q := 1 - P
  have hQ : IsProj Q := complement_projection P hP.1 hP.2
  have hPQ : P * Q = 0 := by
    rw [show Q = 1 - P from rfl, Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]
  have hG : (1 - Pᴴ * P).PosSemidef := by
    rw [hP.1, hP.2]
    exact hQ.posSemidef
  have he : X - P * X * P = Q * X + P * X * Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have ht : (P * X * Q)ᴴ * (Q * X) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Q, hPQ, Matrix.zero_mul]
    simp
  rw [he, sq_add_orthogonal _ _ ht]
  change ‖Q * X‖ ^ 2 + ‖P * X * Q‖ ^ 2 ≤ 2 * Q.trace.re
  rw [← norm_sq_proj Q hQ]
  have hA := right_contraction X Q hXr
  have hB : ‖P * X * Q‖ ≤ ‖Q‖ := calc
    _ = ‖P * (X * Q)‖ := by rw [Matrix.mul_assoc]
    _ ≤ ‖X * Q‖ := left_contraction P _ hG
    _ ≤ ‖Q‖ := left_contraction X Q hXl
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hA 2, pow_le_pow_left₀ (norm_nonneg _) hB 2]

theorem compress_bound (P : M) (hP : IsProj P) (X : M)
    (hX : (1 - Xᴴ * X).PosSemidef) : ‖P * X * P‖ ≤ Real.sqrt P.trace.re := by
  have hQ : IsProj (1 - P) := complement_projection P hP.1 hP.2
  have hG : (1 - Pᴴ * P).PosSemidef := by
    rw [hP.1, hP.2]
    exact hQ.posSemidef
  have he : ‖P‖ = Real.sqrt P.trace.re := by
    rw [← norm_sq_proj P hP, Real.sqrt_sq (norm_nonneg _)]
  calc
    _ = ‖P * (X * P)‖ := by rw [Matrix.mul_assoc]
    _ ≤ ‖X * P‖ := left_contraction P _ hG
    _ ≤ ‖P‖ := left_contraction X P hX
    _ = _ := he

theorem compare_on_original (F G : M →ₗ[ℂ] M) (P Q : M)
    (hP : IsProj P) (hQ : IsProj Q) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ X, ‖F X‖ ≤ ‖X‖)
    (hG : ∀ X, G (P * X * P) = G X)
    (hLocal : ∀ X, P * X = X → X * P = X → ‖F X - G X‖ ≤ ε * ‖X‖)
    (X : M) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef) :
    ‖F X - (G X + (1 - Q) * X * (1 - Q))‖ ≤
      Real.sqrt (2 * (1 - P).trace.re) + ε * Real.sqrt P.trace.re +
        Real.sqrt (1 - Q).trace.re := by
  let A := P * X * P
  let R := 1 - Q
  have hLA : P * A = A := by dsimp [A]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2]
  have hRA : A * P = A := by dsimp [A]; rw [Matrix.mul_assoc (P * X), hP.2]
  have he : F X - (G X + R * X * R) = F (X - A) + (F A - G A) - R * X * R := by
    rw [map_sub, hG X]
    abel
  rw [he]
  have hA := (hF (X - A)).trans (Real.le_sqrt_of_sq_le (compress_error_squared P hP X hl hr))
  have hB := (hLocal A hLA hRA).trans (mul_le_mul_of_nonneg_left (compress_bound P hP X hl) hε)
  have hC := compress_bound R (complement_projection Q hQ.1 hQ.2) X hl
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add hA hB) hC))

end Papers.LowTotalDegree.BCSHalting.ALTReconstructTrim
