import AbstractBinarySpanAngle
import ComplexAngleTransfer

/-! The §6.3 bound for the original complex invariant projections. -/

noncomputable section
namespace HaltingLCS.SpectralRoots.AbstractBinarySpanAngle

open Papers.LowTotalDegree.BCSHalting
open BinaryAdaptedCoordinates HilbertSubgroupProjection

variable {I A G H : Type} [Fintype I] [DecidableEq I]
variable [Ring A] [CharP A 2] [Group G] [RootSystem I A G]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem arbitrary_projection_angle_complex
    (B : BinaryLift (I := I) (A := A) (G := G)) (U : G →* H ≃ₗᵢ[ℂ] H)
    (V W : Submodule (ZMod 2) (Columns (I := I))) (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) :
    ‖(expectation U (spanStabilizer B V)).comp
      (expectation U (spanStabilizer B W)) - expectation U (spanStabilizer B (V ⊓ W))‖ ≤
        (1/10000 : ℝ) := by
  let _ := InnerProductSpace.rclikeToReal ℂ H
  have h := arbitrary_projection_angle B (realRootAction U) V W hr hV hW
  exact ComplexAngleTransfer.angle_bound U (spanStabilizer B V) (spanStabilizer B W)
    (spanStabilizer B (V ⊓ W)) (1/10000 : ℝ) (by norm_num) h


end HaltingLCS.SpectralRoots.AbstractBinarySpanAngle
