import NativeQuadraticAnalyticSelectedActualSecondRoots
import NativeQuadraticAnalyticSelectedActualFirstIdentities

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport HaltingLCSCornerBoundary
open SlofstraSixRows HaltingLCSExtendCornerGerm
open HaltingLCS.LiteralTests

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

theorem marker_relative_lower {Q : M} (hQ : Q.IsHermitian) (hQQ : Q*Q = Q)
    (hne : Q ≠ 0) (B : CornerCoordinates Q) (X : U n) (V : CornerUnitary Q)
    (ε : ℝ) (hpol : ‖(X : M) * Q - V.val‖ / ‖Q‖ ≤ ε) :
    atCorner Q ((X : M) - 1) ‖Q‖ ≤ ε + hsDistance (cornerUnitary B V) 1 := by
  rw [← unitary_identity B hQ hQQ, relative_corner_distance hQ hQQ hne]
  have hsplit : ((X : M) - 1) * Q = ((X : M)*Q - V.val) + (V.val-Q) := by
    rw [Matrix.sub_mul,one_mul,sub_add_sub_cancel]
  unfold atCorner
  rw [hsplit]
  calc
    _ ≤ (‖(X : M)*Q - V.val‖ + ‖V.val-Q‖)/‖Q‖ :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add hpol le_rfl

variable {ι : Type} (ω : Filter ι) (dim : ι → ℕ)
variable (Q : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ) (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i * Q i = Q i)
variable (hne : ∀ i, Q i ≠ 0) (B : ∀ i, CornerCoordinates (Q i))
variable (X : ∀ i, U (Fin (dim i))) (V : ∀ i, CornerUnitary (Q i))
variable (ε : ι → ℝ) (hε : Tendsto ε ω (𝓝 0))
variable (hpol : ∀ i, ‖(X i : Matrix (Fin (dim i)) (Fin (dim i)) ℂ) * Q i - (V i).val‖ / ‖Q i‖ ≤ ε i)

include hQ hQQ hne hε hpol in
theorem selected_marker_distance
    (hm : ∀ᶠ i in ω, 1/8 ≤ atCorner (Q i) ((X i : Matrix (Fin (dim i)) (Fin (dim i)) ℂ) - 1) ‖Q i‖ ^ 2) :
    ∀ᶠ i in ω, 1/4 ≤ hsDistance (cornerUnitary (B i) (V i)) 1 := by
  have hsmall := hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/12))
  filter_upwards [hm,hsmall] with i hi hs
  have hw := marker_relative_lower (hQ i) (hQQ i) (hne i) (B i) (X i) (V i) (ε i) (hpol i)
  let d := atCorner (Q i) ((X i : Matrix (Fin (dim i)) (Fin (dim i)) ℂ) - 1) ‖Q i‖
  have hdn : 0 ≤ d := by unfold d atCorner; positivity
  have hm : 1/3 ≤ d := by
    by_contra! hc
    have hp := (sq_lt_sq₀ hdn (by norm_num : (0 : ℝ) ≤ 1/3)).2 hc
    nlinarith only [hp,hi]
  linarith only [hm,hs,hw]

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.selected_marker_distance
