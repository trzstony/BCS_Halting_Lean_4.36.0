import NativeCVYConcreteOrdinaryRuntime

/-! Independent exact comparisons for the visible CVY test branches. -/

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


local notation "X₀" => (concreteLocations M : Fin n → Point F₀ m₀)

def exposureLaw (d : BitDraw F₀ n m₀ s₀) : Prop :=
  expose (g₀,drawCode E d) = realTest S (nativeTest M X₀ d)

#eval IO.eprintln "CVY exposure: ordinary inner lookup"
theorem expose_ordinary (j : OuterQuestion F₀ n m₀) (l : LocalVerifierSampler.Line F₀ s₀) (u : F₀) :
    exposureLaw S (.inl (j,l,u)) := by
  unfold exposureLaw
  simp only [drawCode,expose,Sum.elim_inl,ordinaryTest,nativeTest,realTest,realAliceKey,realBobFieldKey]
  rw [scalar_lookup S L₀, ordinary_inner_code S l u]

#eval IO.eprintln "CVY exposure: hidden probe"
theorem expose_hidden (j : OuterQuestion F₀ n m₀) (t : F₀) (z : Point F₀ s₀) (u : NonzeroParameter F₀) :
    exposureLaw S (.inr ((j,t,z),some u)) := by
  unfold exposureLaw
  simp only [drawCode,expose,Sum.elim_inr,probeTest,Option.map_some,Option.elim_some,
    hiddenTest,nativeTest,realTest,realAliceKey,realBobFieldKey]
  rw [scalar_lookup S L₀,hidden_code S L₀]

#eval IO.eprintln "CVY exposure: ordinary outer lookup"
theorem expose_direct_ordinary (l : LocalVerifierSampler.Line F₀ m₀) (t : F₀) (z : Point F₀ s₀) :
    exposureLaw S (.inr ((.inl l,t,z),none)) := by
  unfold exposureLaw
  simp only [drawCode,expose,Sum.elim_inr,Sum.elim_inl,probeTest,Option.map_none,Option.elim_none,
    directTest,directBob,outerCode,directOrdinary,nativeTest,realTest,realAliceKey,realBobFieldKey,
    nativeOuterPoint]
  rw [zeroMask S, ordinary_outer_code S l t]

#eval IO.eprintln "CVY exposure: pointed branch at zero"
theorem expose_pointed_zero (i : Fin n) (v : Point F₀ m₀) (z : Point F₀ s₀) :
    exposureLaw S (.inr ((.inr (i,v),0,z),none)) := by
  unfold exposureLaw
  simp [drawCode,expose,probeTest,directTest,directBob,outerCode,directPointed,(E).zero_code,
    nativeTest,realTest,realAliceKey,zeroMask S]

#eval IO.eprintln "CVY exposure: pointed branch off zero"
theorem expose_pointed_nonzero (i : Fin n) (v : Point F₀ m₀) (t : F₀) (z : Point F₀ s₀) (ht : t ≠ 0) :
    exposureLaw S (.inr ((.inr (i,v),t,z),none)) := by
  have hi : ((E).scalar.symm t).val ≠ 0 := fun h => ht ((scalar_index_nonzero S L₀ t).mp h)
  unfold exposureLaw
  simp only [drawCode,expose,Sum.elim_inr,probeTest,Option.map_none,Option.elim_none,directTest,
    directBob,outerCode,directPointed,hi,ite_false,ht,nativeTest,realTest,realAliceKey,
    realBobFieldKey,nativeOuterPoint]
  rw [zeroMask S, pointed_code S i v t]
  rfl

end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_ordinary
#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_hidden
#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_direct_ordinary
#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_pointed_zero
#print axioms HaltingLCS.NativeCVYConcreteExposure.expose_pointed_nonzero
