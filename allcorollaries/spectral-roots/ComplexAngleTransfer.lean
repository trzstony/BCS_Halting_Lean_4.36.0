import ComplexRootSpectral
import AbstractTupleFixedGeometry
import Mathlib.Tactic

/-! The projector-product correlation works for the original complex
unitary action. Passing to a real Hilbert space changes neither fixed
projections nor their real-valued operator norm bounds. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.ComplexAngleTransfer

open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

theorem angle_bound (U : G →* H ≃ₗᵢ[ℂ] H) (P Q R : Subgroup G) (θ : ℝ) (hθ : 0 ≤ θ)
    (hReal : letI := InnerProductSpace.rclikeToReal ℂ H
      ‖(expectation (realRootAction U) P).comp (expectation (realRootAction U) Q) -
        expectation (realRootAction U) R‖ ≤ θ) :
    ‖(expectation U P).comp (expectation U Q) - expectation U R‖ ≤ θ := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  apply ContinuousLinearMap.opNorm_le_bound _ hθ
  intro x
  let T := (expectation (realRootAction U) P).comp (expectation (realRootAction U) Q) -
        expectation (realRootAction U) R
  have hx := T.le_opNorm x
  change ‖expectation (realRootAction U) P (expectation (realRootAction U) Q x) -
        expectation (realRootAction U) R x‖ ≤ _ at hx
  change ‖(fixed (realRootAction U) P).starProjection ((fixed (realRootAction U) Q).starProjection x) -
        (fixed (realRootAction U) R).starProjection x‖ ≤ _ at hx
  rw [same_fixed_projection U Q, same_fixed_projection U P, same_fixed_projection U R] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hReal (norm_nonneg x))

end HaltingLCS.SpectralRoots.ComplexAngleTransfer
