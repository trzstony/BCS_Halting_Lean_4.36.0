import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectionInput
import NativeQuadraticAnalyticSelectedActualCenterPartition
import NativeQuadraticAnalyticSelectedActualSelectedWithTable

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors
open HaltingLCS.AuxiliaryGap.GermALTCenterPartition HaltingLCS.CenterWalk
open CenterSignRounding ALTModelCenterAtoms
open HaltingGroupWitness (value)
open BaseRestrictionGap

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr) (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))

local instance (i : ℕ) : Fintype (V1 (T i)) := actualFirstSpaceFintype T i


def actualAmplificationNeed (i : ℕ) : ℕ := GermFirstBlock.need (D := fun i => V1 (T i)) i

local notation "aNeed" => actualAmplificationNeed T
local notation "aDim" => dimensions dim aNeed
local notation "aApprox" => firstApprox Ω T r hr mark dim U₀ π hd hMean

def actualAmplifiedFirstWalk (i : ℕ) (s : GermFirstBlock.FirstPairs r × V1 (T i)) :=
  (GermFirstBlock.firstRoots aApprox i s.1 s.2).toMul

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualAmplificationNeed
#print axioms HaltingLCS.QuadraticSelected.actualAmplifiedFirstWalk
