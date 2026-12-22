module

public import Papers.LowTotalDegree.BCSHalting.ALTEnergyVectors
public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
import Mathlib.Tactic

/-! The exact commutator-energy triangle under products of contractions.
It is uniform in the finite family size, so applies to every word length
of the coordinate smoothing powers. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTConjugationEnergyProduct

open Matrix ALTMatrixCoarea ALTEnergyVectors ALTContractionLift ALTSignedMatrixFamily
open EffectiveMatrixSOS EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d S : Type} [Fintype d] [DecidableEq d] [Fintype S]
local notation "M" => Matrix d d ℂ
local notation "VEC" => EffectiveMatrixSOS.vec

theorem vector_comm_mul_bound (U : S → unitary M) (X Y : M)
    (hX : Contraction X) (hY : Contraction Y) :
    ‖rawEnergyVec U (X * Y)‖ ≤ ‖rawEnergyVec U X‖ + ‖rawEnergyVec U Y‖ := by
  let p : PiLp 2 (fun _ : S => HS d) :=
    WithLp.toLp 2 (fun j => VEC (commMatrix (U j) X * Y))
  let q : PiLp 2 (fun _ : S => HS d) :=
    WithLp.toLp 2 (fun j => VEC (X * commMatrix (U j) Y))
  have hp : ‖p‖ ≤ ‖rawEnergyVec U X‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ j, ‖VEC (commMatrix (U j) X * Y)‖ ^ 2) ≤
      ∑ j, ‖VEC (commMatrix (U j) X)‖ ^ 2
    simpa only [norm_vec] using
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset S)) =>
        pow_le_pow_left₀ (norm_nonneg _)
          (right_contraction Y (commMatrix (U j) X) (opposite_contraction Y hY)) 2)
  have hq : ‖q‖ ≤ ‖rawEnergyVec U Y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ j, ‖VEC (X * commMatrix (U j) Y)‖ ^ 2) ≤
      ∑ j, ‖VEC (commMatrix (U j) Y)‖ ^ 2
    simpa only [norm_vec] using
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset S)) =>
        pow_le_pow_left₀ (norm_nonneg _)
          (left_contraction X (commMatrix (U j) Y) hX) 2)
  have h : rawEnergyVec U (X * Y) = p + q := by
    apply WithLp.ofLp_injective
    funext j
    change VEC (commMatrix (U j) (X * Y)) =
      VEC (commMatrix (U j) X * Y) + VEC (X * commMatrix (U j) Y)
    rw [← map_add]
    congr 1
    unfold commMatrix
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add hp hq)

theorem raw_comm_mul_bound (U : S → unitary M) (X Y : M)
    (hX : Contraction X) (hY : Contraction Y) :
    √(energy U (X * Y)) ≤ √(energy U X) + √(energy U Y) := by
  simp_rw [← rawEnergy_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact vector_comm_mul_bound U X Y hX hY

end Papers.LowTotalDegree.BCSHalting.ALTConjugationEnergyProduct
