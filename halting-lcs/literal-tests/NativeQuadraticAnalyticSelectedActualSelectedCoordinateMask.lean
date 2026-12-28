import NativeQuadraticAnalyticSelectedActualSelectedBlockCenter
import ActualSelectedRelativeCommutant

set_option autoImplicit false

/-! The live block selected by the actual literal column budgets is the
same mask that supports the internal rank model and the restricted walk. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open Matrix Finset
open CenterSignRounding CenterMarkovBoundary CenterRankClassAlgebra CenterMaskedRankModel
open CornerBasisTransfer
open WeightedPartitionFixed WeightedCutGlobal WeightedAlmostErgodic

noncomputable section

variable {J I K : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [DecidableEq K]
variable (n r : J → ℕ)
variable (T : Model n r ≃⋆ₐ[ℂ] Matrix I I ℂ)
variable (label : J → K) (key : K)

theorem cutBits_fiber_eq :
    cutBits (fiber label key) = WeightedPartitionVarianceSum.bits label key := by
  funext j
  simp [cutBits, fiber, WeightedPartitionVarianceSum.bits]

theorem selectedFiber_cut :
    cutAmbient n r (cutBits (fiber label key)) T =
      CenterPartitionSupport.projection (fullAtoms n r T) label key := by
  rw [cutBits_fiber_eq]
  rfl

theorem selectedFiber_mem :
    cutAmbient n r (cutBits (fiber label key)) T ∈ rankAlgebra n r T := by
  rw [← map_projection, projection_eq_embed]
  exact (in_rankAlgebra n r T _).2 ⟨_,rfl⟩

theorem selectedFiber_coords
    (hLive : CenterPartitionSupport.projection (fullAtoms n r T) label key ≠ 0) :
    Nonempty (CornerCoordinates (cutAmbient n r (cutBits (fiber label key)) T)) := by
  apply exists_basis _ (cutProj_hermitian _ _) (cutProj_sq _ _)
  change cutAmbient n r (cutBits (fiber label key)) T ≠ 0
  rwa [selectedFiber_cut]

end
end HaltingLCS.QuadraticSelected
