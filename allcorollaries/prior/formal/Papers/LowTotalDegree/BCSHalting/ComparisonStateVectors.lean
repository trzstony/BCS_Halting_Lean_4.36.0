module

public import Papers.LowTotalDegree.BCSHalting.ComparisonConditionalGeometry
public import Papers.LowTotalDegree.BCSHalting.ComparisonConditionalOperators
import Mathlib.Tactic

/-! Square-root state vectors connect the real Hilbert projection to the
same density pairing used in the Fourier and parity arguments. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace

variable {N : Type} [Fintype N]

open Classical in
/-- Real linear realization of the square-root Hilbert–Schmidt vectors. -/
noncomputable def stateVector (ρ : DensityMatrix N) :
    Matrix N N ℂ →ₗ[ℝ] PiLp 2 (fun _ : N × N => ℂ) where
  toFun M := WithLp.toLp 2 (fun j => (M * CFC.sqrt ρ.matrix) j.2 j.1)
  map_add' M V := by
    apply WithLp.ofLp_injective
    funext j
    exact congrFun (congrFun (Matrix.add_mul M V _) j.2) j.1
  map_smul' r M := by
    apply WithLp.ofLp_injective
    funext j
    exact congrFun (congrFun (Matrix.smul_mul r M _) j.2) j.1

theorem stateVector_inner (ρ : DensityMatrix N) (U V : Matrix N N ℂ) :
    ⟪stateVector ρ U, stateVector ρ V⟫_ℝ = expect ρ (Uᴴ * V) := by
  rw [← trace_pair_sqrt]
  simp only [PiLp.inner_apply, stateVector, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.inner, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum, mul_comm]

theorem stateVector_norm_sq (ρ : DensityMatrix N) (U : Matrix N N ℂ) :
    ‖stateVector ρ U‖ ^ 2 = expect ρ (Uᴴ * U) := by
  rw [← real_inner_self_eq_norm_sq, stateVector_inner]

omit [Fintype N] in
theorem matrixMean_map {Ω K H : Type*} [Fintype Ω] [DecidableEq K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : Ω → ℝ) (key : Ω → K) (U : Ω → Matrix N N ℂ)
    (L : Matrix N N ℂ →ₗ[ℝ] H) (k : K) :
    FiniteConditionalProjection.mean p key (fun x => L (U x)) k =
      L (FiniteConditionalProjection.matrixMean p key U k) := by
  simp only [FiniteConditionalProjection.mean, FiniteConditionalProjection.matrixMean,
    map_smul, map_sum]

/-- This commutes conditioning past the local embedding and state vectorization. -/
theorem stateVector_mean_left {Ω K n m : Type} [Fintype Ω] [DecidableEq K]
    [Fintype n] [Fintype m] [DecidableEq m]
    (ρ : DensityMatrix (n × m)) (p : Ω → ℝ) (key : Ω → K)
    (U : Ω → Matrix n n ℂ) (k : K) :
    FiniteConditionalProjection.mean p key
      (fun x => stateVector ρ (U x ⊗ₖ (1 : Matrix m m ℂ))) k =
      stateVector ρ (FiniteConditionalProjection.matrixMean p key U k ⊗ₖ 1) :=
  matrixMean_map p key U
    ((stateVector ρ).comp ((Matrix.kroneckerBilinear (R := ℝ)).flip (1 : Matrix m m ℂ))) k

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
