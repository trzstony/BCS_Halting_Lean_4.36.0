import NativeCVYConcreteKeys
import NativeCVYLineLookup

/-! Exact runtime ordinal lookup for the endpoints and ambient names of ordinary CVY lines. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeCVYConcreteExposure

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple CanonicalVerifierLines
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYGeometryExact HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYIndexedLaw
open HaltingLCS.NativeCVYConcreteCodes HaltingLCS.NativeCVYExposureExact
open HaltingLCS.NativeCVYPointLookup HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYTestExposure
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

noncomputable section

variable {n : ℕ} (S : Selected n)

local notation "M" => S.modulus
local notation "F₀" => K S.modulus
local notation "e₀" => manuscriptFieldBits n
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "L₀" => nativeLocations n
local notation "g₀" => geometry (n,L₀)
local notation "E" => codes S L₀

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = e₀) := ⟨S.degree⟩

#eval IO.eprintln "CVY exposure: ordinary endpoints"
theorem line_lookup (b : Bool) (l : LocalVerifierSampler.Line F₀ (manuscriptDim (n,b))) :
    (side (n,b)).1.getD ((ordinaryCodes S b).symm l).val (0,0) = canonicalPair M S.monic S.degree l := by
  change (ordinaryLines (profile (n,b))).getD _ _ = _
  rw [ordinaryCodes_symm_val S, profile_eq S]
  exact ordinaryLineLookup M S.monic S.degree (manuscriptBudget n) S.leading
    (manuscriptScalarBudget_admits (n,b)) (manuscriptBudget_admits (n,b)) l

theorem sideAmbient_lookup (b : Bool) (v : Point F₀ (manuscriptDim (n,b))) :
    (side (n,b)).2.getD (pointLabel (label M) v).val [] = pointWord M v := by
  cases b
  · change (outerSide g₀).2.getD _ _ = _
    rw [← pointDecode_index S m₀ v]
    exact outer_lookup S L₀ v
  · change (innerSide g₀).2.getD _ _ = _
    rw [← pointDecode_index S s₀ v]
    exact inner_lookup S L₀ v


end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.line_lookup
#print axioms HaltingLCS.NativeCVYConcreteExposure.sideAmbient_lookup
