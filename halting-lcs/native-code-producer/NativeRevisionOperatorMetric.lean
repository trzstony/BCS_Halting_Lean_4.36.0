import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
import Mathlib.Tactic

/-! Exact normalized Hilbert-Schmidt conventions for arbitrary reflections. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting SlofstraSixRows BaseRestrictionGap
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {d V : Type} [Fintype d] [DecidableEq d]

/-- The manuscript's normalized squared Hilbert–Schmidt row defect,
including all three commutation differences, in the given slot order. -/
def rowDefect (Z : V → U d) (v : Fin 3 → V) (b : Bool) : ℝ :=
  hsDistance (Z (v 0) * Z (v 1) * Z (v 2)) (if b then -1 else 1) ^ 2 +
    hsDistance (Z (v 0) * Z (v 1)) (Z (v 1) * Z (v 0)) ^ 2 +
    hsDistance (Z (v 0) * Z (v 2)) (Z (v 2) * Z (v 0)) ^ 2 +
    hsDistance (Z (v 1) * Z (v 2)) (Z (v 2) * Z (v 1)) ^ 2

theorem rowDefect_nonneg (Z : V → U d) (v : Fin 3 → V) (b : Bool) :
    0 ≤ rowDefect Z v b := by unfold rowDefect; positivity

open Matrix
/-- Squaring the prior normalized Frobenius metric gives precisely
the manuscript's normalized matrix trace of A†A. -/
theorem hsDistance_squared_trace (A B : U d) :
    hsDistance A B ^ 2 =
      (Matrix.trace (((A : Matrix d d ℂ) - (B : Matrix d d ℂ))ᴴ *
        ((A : Matrix d d ℂ) - (B : Matrix d d ℂ)))).re / Fintype.card d := by
  let C : Matrix d d ℂ := (A : Matrix d d ℂ) - (B : Matrix d d ℂ)
  have hC : 0 ≤ (Matrix.trace (Cᴴ * C)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
      Matrix.conjTranspose_apply]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  unfold hsDistance
  change (‖C‖ / Real.sqrt (Fintype.card d)) ^ 2 = _
  rw [div_pow, frobenius_eq_sqrt_trace, Real.sq_sqrt hC, Real.sq_sqrt (by positivity)]

theorem involutive_of_selfAdjoint (A : U d) (h : (A : Matrix d d ℂ)ᴴ = (A : Matrix d d ℂ)) :
    A*A=1 := by
  have hu : (A : Matrix d d ℂ)ᴴ * (A : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self A
  rw [h] at hu
  exact Subtype.ext hu


/-- Explicit manuscript formula, written using matrix operations only. -/
def normalizedHS2 (A : Matrix d d ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * A)).re / Fintype.card d

theorem rowDefect_matrix (Z : V → U d) (v : Fin 3 → V) (b : Bool) :
    let a : Matrix d d ℂ := Z (v 0)
    let c : Matrix d d ℂ := Z (v 1)
    let e : Matrix d d ℂ := Z (v 2)
    rowDefect Z v b = normalizedHS2 (a*c*e - (if b then -1 else 1)) +
      normalizedHS2 (a*c-c*a) + normalizedHS2 (a*e-e*a) + normalizedHS2 (c*e-e*c) := by
  cases b <;> simp [rowDefect, normalizedHS2, hsDistance_squared_trace, Submonoid.coe_mul, Unitary.coe_neg]


end
end HaltingLCS.NativeRevisionOperator

#print axioms HaltingLCS.NativeRevisionOperator.hsDistance_squared_trace
#print axioms HaltingLCS.NativeRevisionOperator.involutive_of_selfAdjoint

#print axioms HaltingLCS.NativeRevisionOperator.rowDefect_matrix
