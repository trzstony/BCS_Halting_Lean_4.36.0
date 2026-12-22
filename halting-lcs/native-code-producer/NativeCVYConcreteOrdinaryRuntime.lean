import NativeCVYConcreteOrdinary

/-! The two runtime ordinary CVY tests use the checked semantic point lookup. -/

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

attribute [local irreducible] profile ordinaryLines ambient scalars ordinaryCodes

#eval IO.eprintln "CVY exposure: runtime inner ordinary point"
theorem ordinary_inner_code (l : LocalVerifierSampler.Line F₀ s₀) (u : F₀) :
    nativePointCode (ordinaryInnerPoint (g₀,((E).innerLine.symm l).val,((E).scalar.symm u).val)) =
      (pointLabel (label M) (CanonicalVerifierLines.point (label M) l u)).val := by
  have hside : innerSide g₀ = side (n,true) := rfl
  have hindex : ((E).innerLine.symm l).val = ((ordinaryCodes S true).symm l).val := by
    unfold codes
    rfl
  unfold ordinaryInnerPoint
  rw [hside, hindex]
  exact ordinary_code S true l u

#eval IO.eprintln "CVY exposure: runtime outer ordinary point"
theorem ordinary_outer_code (l : LocalVerifierSampler.Line F₀ m₀) (t : F₀) :
    nativePointCode (ordinaryOuterPoint (g₀,((E).outerLine.symm l).val,((E).scalar.symm t).val)) =
      (pointLabel (label M) (CanonicalVerifierLines.point (label M) l t)).val := by
  have hside : outerSide g₀ = side (n,false) := rfl
  have hindex : ((E).outerLine.symm l).val = ((ordinaryCodes S false).symm l).val := by
    unfold codes
    rfl
  unfold ordinaryOuterPoint
  rw [hside, hindex]
  exact ordinary_code S false l t


end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.ordinary_inner_code
#print axioms HaltingLCS.NativeCVYConcreteExposure.ordinary_outer_code
