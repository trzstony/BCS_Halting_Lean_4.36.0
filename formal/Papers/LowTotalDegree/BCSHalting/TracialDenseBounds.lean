module

public import Papers.LowTotalDegree.BCSHalting.TracialBoundedAlgebra
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
import Mathlib.Tactic

/-! The dense embedding preserves the exact limiting normalized HS norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialDenseBounds

open Filter Topology UniformSpace Matrix TracialMatrixQuotient TracialLimitFunctional
open TracialHilbertAction TracialQuotientAction TracialBoundedClosure TracialBoundedAlgebra
open BaseRestrictionGap (U)
open SlofstraSixRows (frobenius_unitary_mul frobenius_mul_unitary)
open TracialUnitaryQuotient (GroupQuotient)
open scoped Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

abbrev dense (A : BSeq dim) : L2 dim Ω := (q dim Ω A : E dim Ω)

set_option maxHeartbeats 700000 in
-- Elaborate the trace-defined norm and canonical completion embedding together.
theorem dense_norm_limit (A : BSeq dim) :
    Tendsto (fun i => norm₂ dim i (A.val i)) Ω (𝓝 ‖dense dim Ω A‖) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (star_mul_self_limit dim Ω A)
  have he : (Real.sqrt ∘ fun i => norm₂ dim i (A.val i) ^ 2) =
      fun i => norm₂ dim i (A.val i) :=
    funext fun i => Real.sqrt_sq (norm₂_nonneg dim i _)
  rw [he] at h
  have heNorm : ‖dense dim Ω A‖ = ‖(q dim Ω A : E dim Ω)‖ :=
    Completion.norm_coe (q dim Ω A)
  rw [heNorm]
  exact h

set_option maxHeartbeats 700000 in
-- Transport the coordinate difference through the completed Hilbert norm.
theorem dense_dist_limit (A B : BSeq dim) :
    Tendsto (fun i => norm₂ dim i (A.val i - B.val i)) Ω (𝓝 ‖dense dim Ω A - dense dim Ω B‖) := by
  have h := dense_norm_limit dim Ω (A - B)
  change Tendsto (fun i => norm₂ dim i (A.val i - B.val i)) Ω (𝓝 ‖dense dim Ω (A - B)‖) at h
  have he : dense dim Ω (A - B) = dense dim Ω A - dense dim Ω B := by
    change ((q dim Ω (A - B) : E dim Ω) : Completion (E dim Ω)) =
      (q dim Ω A : Completion (E dim Ω)) - (q dim Ω B : Completion (E dim Ω))
    rw [(q dim Ω).map_sub, Completion.coe_sub]
  rwa [he] at h

set_option maxHeartbeats 700000 in
-- The quotient projection and completion embedding are both complex-linear.
def denseLinear : BSeq dim →ₗ[ℂ] L2 dim Ω where
  toFun := dense dim Ω
  map_add' A B := by
    change ((q dim Ω (A + B) : E dim Ω) : Completion (E dim Ω)) =
      (q dim Ω A : Completion (E dim Ω)) + (q dim Ω B : Completion (E dim Ω))
    rw [(q dim Ω).map_add, Completion.coe_add]
  map_smul' c A := by
    change ((q dim Ω (c • A) : E dim Ω) : Completion (E dim Ω)) =
      c • (q dim Ω A : Completion (E dim Ω))
    rw [← Completion.coe_smul]
    rfl

theorem denseCarrier_convex (K : ℝ) : Convex ℝ (carrier dim (dense dim Ω) K) := by
  have h : (denseLinear dim Ω : BSeq dim → L2 dim Ω) = dense dim Ω := rfl
  rw [← h]
  exact carrier_convex dim (denseLinear dim Ω) K

end Papers.LowTotalDegree.BCSHalting.TracialDenseBounds
