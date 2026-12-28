import NativeRevisionConsequencesTraceCore
import Papers.LowTotalDegree.BCSHalting.ComparisonFourierStrategy

/-! Explicit maximally entangled density, with the standard transpose
identity, without importing unrelated CVY-rounding modules. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionConsequencesTraceState
open Matrix QuantumParallelRepetition
open NativeRevisionConsequencesTraceCore
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
local notation "Mat" => Matrix N N ℂ

private def diagonalVector (p : N × N) : ℂ := if p.1 = p.2 then 1 else 0

omit [Fintype N] [Nonempty N] in
private theorem star_diagonalVector (p : N × N) : star (diagonalVector p) = diagonalVector p := by
  simp only [diagonalVector]
  split <;> simp

def maxDensity (N : Type) [Fintype N] [DecidableEq N] : Matrix (N × N) (N × N) ℂ :=
  ((Fintype.card N : ℝ)⁻¹) • Matrix.vecMulVec diagonalVector (star diagonalVector)

theorem maxDensity_psd : (maxDensity N).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (smul_nonneg (by positivity)
    (Matrix.posSemidef_vecMulVec_self_star _).nonneg)

theorem maxDensity_trace : (maxDensity N).trace = 1 := by
  rw [maxDensity, Matrix.trace_smul,Matrix.trace_vecMulVec]
  have h : diagonalVector ⬝ᵥ star (diagonalVector (N := N)) = (Fintype.card N : ℂ) := by
    simp [dotProduct,Fintype.sum_prod_type,diagonalVector,Finset.sum_ite_eq]

  rw [h,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (by positivity)

omit [Nonempty N] in
theorem maxDensity_pairTrace (A B : Mat) :
    (((Aᵀ ⊗ₖ B) * maxDensity N).trace).re = normTrace (A * B) := by
  rw [maxDensity,mul_smul_comm, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  have h : ((Aᵀ ⊗ₖ B) *ᵥ diagonalVector) ⬝ᵥ star (diagonalVector (N := N)) =
      (A * B).trace := by
    simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,diagonalVector,mul_ite,
      mul_one,mul_zero,Matrix.mulVec,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    simp [Finset.sum_ite_eq,mul_ite]
    rw [Finset.sum_comm]

  rw [h,normTrace_apply,Complex.real_smul,Complex.re_ofReal_mul]
  rw [div_eq_inv_mul]

end
end HaltingLCS.NativeRevisionConsequencesTraceState
#print axioms HaltingLCS.NativeRevisionConsequencesTraceState.maxDensity_pairTrace
