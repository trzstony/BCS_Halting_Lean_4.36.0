import NativeCVYConcreteBranchTests

/-! Each emitted visible question, comparison parameter, and branch tag agrees with its typed test. -/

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


theorem expose_exact (d : BitDraw F₀ n m₀ s₀) :
    expose (g₀,drawCode E d) =
      realTest S (nativeTest M (concreteLocations M : Fin n → Point F₀ m₀) d) := by
  change exposureLaw S d
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,q⟩
  · exact expose_ordinary S j l u
  · cases q with
    | some u => exact expose_hidden S j t z u
    | none =>
      rcases j with l | ⟨i,v⟩
      · exact expose_direct_ordinary S l t z
      · by_cases ht : t = 0
        · subst t
          exact expose_pointed_zero S i v z
        · exact expose_pointed_nonzero S i v t z ht

end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_exact
