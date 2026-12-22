module

public import Papers.LowTotalDegree.BCSHalting.EJVertexMovement
public import Papers.LowTotalDegree.BCSHalting.KazhdanDisplacement
import Mathlib.Tactic

/-! Transport of the checked real Hilbert-space estimates to the
actual complex unitary actions used by Section 6. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJComplexDiagonal

open EJDiagonalAssembly EJVertexMovement CorrectedCodeMatrixAction
open EJKazhdanScalars HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def realAction (U : G →* H ≃ₗᵢ[ℂ] H) : G →* H ≃ₗᵢ[ℝ] H where
  toFun g := ⟨(U g).toLinearEquiv.restrictScalars ℝ, (U g).norm_map⟩
  map_one' := by
    ext v
    change U 1 v = v
    rw [map_one]
    rfl
  map_mul' g h := by
    ext v
    change U (g * h) v = U g (U h v)
    exact act_mul U g h v

theorem realAction_apply (U : G →* H ≃ₗᵢ[ℂ] H) (g : G) (v : H) :
    realAction U g v = U g v := rfl

theorem orthogonal_realAction (U : G →* H ≃ₗᵢ[ℂ] H) (P : Subgroup G)
    (v : H) (hv : v ∈ (fixed U P)ᗮ) :
    letI := InnerProductSpace.rclikeToReal ℂ H
    v ∈ (fixed (realAction U) P)ᗮ := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  apply (Submodule.mem_orthogonal _ _).2
  intro w hw
  have hw' : w ∈ fixed U P := hw
  change (⟪w, v⟫_ℂ).re = 0
  rw [(Submodule.mem_orthogonal _ _).1 hv w hw']
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] [CompleteSpace H]

theorem diagonal_complex_of_relative (hd : 3 ≤ Fintype.card I)
    (U : elementary I MatrixMachineWitness.A →* H ≃ₗᵢ[ℂ] H) (v : H)
    (hv : v ∈ (fixed U ⊤)ᗮ)
    (hRel : letI := InnerProductSpace.rclikeToReal ℂ H
            RelativeMovement (threeColor hd) (realAction U) v) :
    ∃ s : SigmaIndex I,
      diagonalConstant (Fintype.card I) * ‖v‖ ≤ ‖U (sigma s) v - v‖ := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  exact exact_diagonal_movement_of_relative hd (realAction U) v
    (orthogonal_realAction U ⊤ v hv) hRel

theorem all_elements_complex_of_relative (hd : 3 ≤ Fintype.card I)
    (U : elementary I MatrixMachineWitness.A →* H ≃ₗᵢ[ℂ] H) (v : H) (δ : ℝ)
    (hRel : letI := InnerProductSpace.rclikeToReal ℂ H
            ∀ w : H, RelativeMovement (threeColor hd) (realAction U) w)
    (hgen : ∀ s : SigmaIndex I, ‖U (sigma s) v - v‖ ≤ δ)
    (g : elementary I MatrixMachineWitness.A) :
    ‖U g v - v‖ ≤ (2 / diagonalConstant (Fintype.card I)) * δ := by
  let V := fixed U ⊤
  let p := V.starProjection v
  have hp : p ∈ V := V.starProjection_apply_mem v
  have hpFix (a : elementary I MatrixMachineWitness.A) : U a p = p :=
    hp a (Subgroup.mem_top _)
  have hpOrth : v - p ∈ Vᗮ := V.sub_starProjection_mem_orthogonal v
  have h := KazhdanDisplacement.displacement_bound U sigma v p hpFix
    (diagonalConstant (Fintype.card I)) δ (diagonalConstant_pos _)
    (diagonal_complex_of_relative hd U (v - p) hpOrth (hRel _)) hgen g
  calc
    _ ≤ 2 * δ / diagonalConstant (Fintype.card I) := h
    _ = _ := by ring

end Papers.LowTotalDegree.BCSHalting.EJComplexDiagonal
