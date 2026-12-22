import NativeCVYPacketCore
import NativeCVYRawTestLaw

/-! The full weighted emitted CVY packet law, including all numeric question IDs,
metadata, and comparison columns, with its original application point law. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeCVYFullPacketLaw

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple
open ProjectionPCPFieldBitNativeCodec (Modulus)
open HaltingLCS.NativeCVYInventory HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYGeometryExact HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeCVYDrawOccurrences HaltingLCS.NativeCVYOccurrenceLaw
open HaltingLCS.NativeCVYDrawTransport HaltingLCS.NativeCVYIndexedLaw
open HaltingLCS.NativeCVYConcreteCodes HaltingLCS.NativeCVYConcreteExposure
open HaltingLCS.NativeCVYTestExposure HaltingLCS.NativeCVYPackets
open HaltingLCS.NativeCVYDensePackets HaltingLCS.NativeCVYPacketProducer HaltingLCS.NativeCVYPrepared
open HaltingLCS.NativeCodeFourierTickets (Packet)

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq
attribute [local instance] HaltingLCS.NativeCVYDrawTransport.nativeCharP

noncomputable section

variable {n : ℕ} (S : Selected n)

local notation "M" => S.modulus
local notation "F₀" => K S.modulus
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "L₀" => nativeLocations n
local notation "g₀" => geometry (n,L₀)
local notation "E" => codes S L₀

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨S.degree⟩

/-- Exact approved finite expectation law for the entire produced table.
The incoming point-law certificate concerns only the application's slot
selection; no CVY draw, field name, or column list is supplied. -/
theorem densePackets_exactLaw (p : List PointMass) (μ : PMF (Fin n))
    (hμ : ∀ f : ℕ → ℝ, expectation p f = bitRealExpect μ (fun i => f i.val))
    (f : PacketCore → ℝ) :
    expectation ((densePackets (n,p)).map (fun q => (packetCore q,q.2.2.2))) f =
      bitRealExpect ((drawFrom (weightedOuter (F := F₀) μ (manuscriptDim_pos (n,false)))
        (manuscriptDim_pos (n,true))).map (testForDraw (concreteLocations M : Fin n → Point F₀ m₀)))
        (f ∘ compileTestCore (n := n) ∘ realTest S ∘ reparamTest M (actualReparam M)) := by
  rw [expectation_compile]
  exact rawTests_exactLaw S p μ hμ (f ∘ compileTestCore (n := n))

end

end HaltingLCS.NativeCVYFullPacketLaw

#print axioms HaltingLCS.NativeCVYFullPacketLaw.densePackets_exactLaw
#print axioms HaltingLCS.NativeCVYFullPacketLaw.densePacketPayloads_exact
