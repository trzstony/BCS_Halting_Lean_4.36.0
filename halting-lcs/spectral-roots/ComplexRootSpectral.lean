import AbstractEJRectangleGap
import Mathlib.Tactic

/-! The realification used by the spectral argument leaves the same
original complex invariant projections and movement norms. -/

noncomputable section

namespace HaltingLCS.SpectralRoots

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection
open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def realRootAction (U : G →* H ≃ₗᵢ[ℂ] H) : G →* H ≃ₗᵢ[ℝ] H where
  toFun g := ⟨(U g).toLinearEquiv.restrictScalars ℝ, (U g).norm_map⟩
  map_one' := by
    ext v
    change U 1 v = v
    rw [map_one]; rfl
  map_mul' g h := by
    ext v
    exact act_mul U g h v

theorem realRootAction_apply (U : G →* H ≃ₗᵢ[ℂ] H) (g : G) (v : H) :
    realRootAction U g v = U g v := rfl

variable [CompleteSpace H]

theorem same_fixed_projection (U : G →* H ≃ₗᵢ[ℂ] H) (P : Subgroup G) (v : H) :
    letI := InnerProductSpace.rclikeToReal ℂ H
    (fixed (realRootAction U) P).starProjection v = (fixed U P).starProjection v := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (fixed U P).starProjection_apply_mem v
  · intro w hw
    have hw' : w ∈ fixed U P := hw
    change (⟪v - (fixed U P).starProjection v, w⟫_ℂ).re = 0
    rw [(fixed U P).starProjection_inner_eq_zero v w hw']
    rfl

variable {I A M : Type} [Group M] [Ring A] [CharP A 2] [RootSystem I A M]

/-- Exact six-rectangle estimate for the original complex representation,
not only its underlying real representation. -/
theorem distance_le_eight_complex (color : I → Fin 3) (hSurj : Function.Surjective color)
    (U : M →* H ≃ₗᵢ[ℂ] H) (v : H) (η : ℝ)
    (hη : ∀ b c : Fin 3, b ≠ c →
      ∀ g ∈ AbstractEJRootBlocks.block (A := A) color b c, ‖U g v - v‖ ≤ η) :
    ‖(fixed U ⊤)ᗮ.starProjection v‖ ≤ 8*η := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  have h := AbstractEJRectangleGap.distance_le_eight (A := A) color (realRootAction U) hSurj v η
    (by simpa only [realRootAction_apply] using hη)
  simpa only [Submodule.starProjection_orthogonal_val, same_fixed_projection] using h

end HaltingLCS.SpectralRoots
