import NativeCVYConcreteExposure

/-! Exact pushforward of the weighted CVY draw law to visible tests. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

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


#eval IO.eprintln "CVY raw tests: exact weighted exposure law"
theorem rawTests_exactLaw (p : List PointMass) (μ : PMF (Fin n))
    (hμ : ∀ f : ℕ → ℝ, expectation p f = bitRealExpect μ (fun i => f i.val))
    (f : RawTest → ℝ) :
    expectation (draws (countsOf g₀,p)) (fun d => f (expose (g₀,d))) =
      bitRealExpect ((drawFrom (weightedOuter (F := F₀) μ (manuscriptDim_pos (n,false)))
        (manuscriptDim_pos (n,true))).map (testForDraw (concreteLocations M : Fin n → Point F₀ m₀)))
        (f ∘ realTest S ∘ reparamTest M (actualReparam M)) := by
  let X : Fin n → Point F₀ m₀ := concreteLocations M
  let w : PMF (OuterQuestion F₀ n m₀) :=
    weightedOuter (F := F₀) μ (manuscriptDim_pos (n,false))
  let hs : 0 < s₀ := manuscriptDim_pos (n,true)
  let law : PMF (BitDraw F₀ n m₀ s₀) := drawFrom w hs
  calc
    _ = bitRealExpect (law.map (nativeTest M X)) (f ∘ realTest S) := by
      rw [draws_fullLaw E p μ (manuscriptDim_pos (n,false)) hs hμ,
        bitRealExpect_map law (nativeTest M X) (f ∘ realTest S)]
      change bitRealExpect law (fun d => f (expose (g₀,drawCode E d))) =
        bitRealExpect law (fun d => f (realTest S (nativeTest M X d)))
      exact congrArg (bitRealExpect law) (funext (fun d => congrArg f (expose_exact S d)))
    _ = _ := by
      have h := nativeTestLaw_transport M X w hs
      change law.map (nativeTest M X) =
        (law.map (testForDraw X)).map (reparamTest M (actualReparam M)) at h
      rw [h]
      exact bitRealExpect_map (law.map (testForDraw X))
        (reparamTest M (actualReparam M)) (f ∘ realTest S)

end

end HaltingLCS.NativeCVYFullPacketLaw

#print axioms HaltingLCS.NativeCVYFullPacketLaw.rawTests_exactLaw
