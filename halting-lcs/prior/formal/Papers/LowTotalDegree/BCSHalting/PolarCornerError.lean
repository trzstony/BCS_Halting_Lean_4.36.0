module

public import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
public import Papers.LowTotalDegree.BCSHalting.AbstentionOverlap
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Exact trace comparison for replacing a block compression by its polar unitary. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PolarCornerError

open Matrix SlofstraSixRows
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

theorem norm_sq_gram (A : Matrix n n ℂ) : ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [frobenius_eq_sqrt_trace, Real.sq_sqrt]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1

theorem square_difference (A B : Matrix n n ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (Matrix.trace (Bᴴ * A)).re := by
  simp only [norm_sq_gram, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re]
  have he : (Aᴴ * B)ᴴ = Bᴴ * A := by simp
  rw [← he, Matrix.trace_conjTranspose]
  simp only [Complex.star_def, Complex.conj_re]
  ring

/-- Once the corner polar factor and its positive modulus are supplied,
the original-space squared error is no larger than the squared commutator. -/
theorem polar_error (U : unitary (Matrix n n ℂ)) (Q V : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hQ₂ : Q * Q = Q)
    (hV₀ : Vᴴ * V = Q) (hV₁ : V * Vᴴ = Q)
    (hmod : (Vᴴ * (U : Matrix n n ℂ) * Q).IsHermitian)
    (hsmall : (Vᴴ * (U : Matrix n n ℂ) * Q) ^ 2 ≤ Vᴴ * (U : Matrix n n ℂ) * Q) :
    ‖(U : Matrix n n ℂ) * Q - V‖ ^ 2 ≤
      ‖(U : Matrix n n ℂ) * Q - Q * (U : Matrix n n ℂ)‖ ^ 2 := by
  let A : Matrix n n ℂ := U
  let X := Vᴴ * A * Q
  have hN : ‖V‖ ^ 2 = (Matrix.trace Q).re := by rw [norm_sq_gram, hV₀]
  have hQnorm : ‖Q‖ ^ 2 = (Matrix.trace Q).re := by rw [norm_sq_gram, hQ.eq, hQ₂]
  have hpos : (X - X ^ 2).PosSemidef := (sub_nonneg.mpr hsmall).posSemidef
  have ht := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at ht
  have he : X ^ 2 = Q * (Aᴴ * Q * A) * Q := by
    calc
      X ^ 2 = Xᴴ * X := by rw [hmod.eq, pow_two]
      _ = Q * Aᴴ * (V * Vᴴ) * A * Q := by
        simp only [X, Matrix.conjTranspose_mul, hQ.eq, Matrix.conjTranspose_conjTranspose,
          mul_assoc]
      _ = _ := by rw [hV₁]; simp only [mul_assoc]
  have htrace : Matrix.trace ((Q * A)ᴴ * (A * Q)) = Matrix.trace (X ^ 2) := by
    rw [he, Matrix.conjTranspose_mul, hQ.eq]
    let W := Aᴴ * Q * A
    change Matrix.trace (Aᴴ * Q * (A * Q)) = Matrix.trace (Q * W * Q)
    rw [Matrix.trace_mul_comm (Q * W) Q, ← mul_assoc Q Q W, hQ₂, Matrix.trace_mul_comm Q W]
    simp only [W, mul_assoc]
  rw [square_difference, square_difference, frobenius_unitary_mul U,
    frobenius_mul_unitary U, hN, hQnorm, htrace]
  rw [show Vᴴ * ((U : Matrix n n ℂ) * Q) = X by simp only [X, A, mul_assoc]]
  linarith only [ht]

theorem polar_error_of_effect (U : unitary (Matrix n n ℂ)) (Q V : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (hQ₂ : Q * Q = Q)
    (hV₀ : Vᴴ * V = Q) (hV₁ : V * Vᴴ = Q)
    (hmod : (Vᴴ * (U : Matrix n n ℂ) * Q).PosSemidef)
    (hcap : (1 - Vᴴ * (U : Matrix n n ℂ) * Q).PosSemidef) :
    ‖(U : Matrix n n ℂ) * Q - V‖ ^ 2 ≤
      ‖(U : Matrix n n ℂ) * Q - Q * (U : Matrix n n ℂ)‖ ^ 2 := by
  apply polar_error U Q V hQ hQ₂ hV₀ hV₁ hmod.isHermitian
  rw [pow_two]
  exact sub_nonneg.mp (effect_square_le hmod hcap).nonneg

end Papers.LowTotalDegree.BCSHalting.PolarCornerError
