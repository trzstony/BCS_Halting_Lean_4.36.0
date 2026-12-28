import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualFirstStage
import GermALTCenterPartition

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition
open BaseRestrictionGap

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim : ℕ → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr) (hd : ∀ n, 0 < dim n)

abbrev actualFirstSpaceFintype (i : ℕ) : Fintype (V1 (T i)) :=
  Fintype.ofEquiv _ (firstBasis (T i)).equivFun.symm.toEquiv

set_option linter.defProp false in
/-- Keep the inferred, dependent exact result type from the rank and
center reconstruction theorem, with the literal first root data. -/
def actualRankAndPartition (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) (Ω : Filter ℕ) (𝓝 0)) :=
  @actual_rank_and_center_partition r hr ⟨hr⟩ (fun n => V1 (T n)) (fun n => V2 (T n))
    (actualFirstSpaceFintype T) _ _ _ _ dim Ω (firstApprox Ω T r hr mark dim U₀ π hd hMean)
    (firstApprox_unit_nonzero Ω T r hr mark dim U₀ π hd hMean) hΩ hd

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualRankAndPartition
