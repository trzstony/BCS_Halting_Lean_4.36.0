module

public import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
public import Papers.LowTotalDegree.BCSHalting.EffectiveCommutatorSOS
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Evaluate a finite group-algebra sum-of-squares certificate on the actual
normalized Hilbert–Schmidt space. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS

open Matrix Finset EffectiveConjugationError EffectiveCommutatorSOS SlofstraSixRows
open scoped ComplexOrder Matrix.Norms.Frobenius InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev HS (n : Type) := EuclideanSpace ℂ (n × n)

noncomputable def vec : Matrix n n ℂ →ₗ[ℂ] HS n where
  toFun A := WithLp.toLp 2 fun i => A i.1 i.2
  map_add' A B := by
    apply WithLp.ofLp_injective
    rfl
  map_smul' r A := by
    apply WithLp.ofLp_injective
    rfl

theorem norm_vec (A : Matrix n n ℂ) : ‖vec A‖ = ‖A‖ := by
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Fintype.sum_prod_type, vec, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Real.rpow_two]

noncomputable def normalizedVec : Matrix n n ℂ →ₗ[ℂ] HS n :=
  (((Real.sqrt (Fintype.card n : ℝ))⁻¹ : ℝ) : ℂ) • vec

theorem norm_normalizedVec (A : Matrix n n ℂ) :
    ‖normalizedVec A‖ = ‖A‖ / Real.sqrt (Fintype.card n : ℝ) := by
  simp only [normalizedVec, LinearMap.smul_apply, norm_smul, Complex.norm_real, norm_vec,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [mul_comm, ← div_eq_mul_inv]

theorem normalizedVec_mem_unitBall (X : Matrix n n ℂ) (hX : (1 - Xᴴ * X).PosSemidef) :
    ‖normalizedVec X‖ ≤ 1 := by
  have h := left_contraction X 1 hX
  rw [Matrix.mul_one, frobenius_eq_sqrt_trace (1 : Matrix n n ℂ),
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Complex.natCast_re] at h
  rw [norm_normalizedVec]
  exact div_le_one_of_le₀ h (Real.sqrt_nonneg _)

def conjugate (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (u : Matrix n n ℂ) * X * (u : Matrix n n ℂ)ᴴ

variable {J S : Type} [Fintype J] [Fintype S]

/-- Actual matrix evaluation of an exhibited SOS identity, with a bounded
coefficient mass and exact test tolerances for the word identifications. -/
theorem matrix_certificate (X : Matrix n n ℂ)
    (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef)
    (raw collected : J → unitary (Matrix n n ℂ)) (c : J → ℂ)
    (sq : S → HS n) {β : ℚ} (hβ : 0 < β) (massBound : ℕ)
    (hmass : (∑ i, ‖c i‖) ≤ massBound)
    (htest : ∀ i, hsDistance (raw i * (collected i)⁻¹) 1 ≤ rationalTolerance β massBound)
    (C energy defect : ℝ)
    (hsos : form (normalizedVec X) c (fun i => normalizedVec (conjugate (raw i) X)) =
      ∑ j, ‖sq j‖ ^ 2)
    (hform : form (normalizedVec X) c (fun i => normalizedVec (conjugate (collected i) X)) =
      C * energy - defect + (β : ℝ) / 2 * ‖normalizedVec X‖ ^ 2) :
    defect ≤ C * energy + β := by
  have hε : 0 ≤ (rationalTolerance β massBound : ℝ) := by
    exact_mod_cast (rationalTolerance_pos hβ massBound).le
  apply evaluate_sos (normalizedVec X) (normalizedVec_mem_unitBall X hl) c
    (fun i => normalizedVec (conjugate (raw i) X))
    (fun i => normalizedVec (conjugate (collected i) X)) sq _ _ _ _ _
    hε ?_ (rationalTolerance_budget hβ massBound c hmass) hsos hform
  intro i
  rw [← map_sub, norm_normalizedVec]
  exact conjugation_error_of_test X hl hr (raw i) (collected i) (htest i)

end Papers.LowTotalDegree.BCSHalting.EffectiveMatrixSOS
