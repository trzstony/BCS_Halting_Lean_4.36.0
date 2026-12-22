import NativeCVYPointLookup
import NativeCVYPackets
import NativeCVYTestExposure

/-! Semantic CVY question names and exact key injectivity. -/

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

def realAliceKey : AliceQuestion F₀ n m₀ s₀ → AliceKey
  | .inl (j,l) => (outerCode E j,.inl ((E).innerLine.symm l).val)
  | .inr (j,t,z) => (outerCode E j,.inr (((E).scalar.symm t).val,((E).innerPoint.symm z).val))

def realBobFieldKey : BobFieldQuestion F₀ n m₀ s₀ → BobKey
  | .inl (j,y) => .inl (outerCode E j,(pointLabel (label M) y).val)
  | .inr x => .inr (.inl (pointLabel (label M) x).val)

#eval IO.eprintln "CVY exposure: outer key injectivity"
theorem outerCode_injective : Function.Injective (outerCode (n := n) E) := by
  intro a b h
  rcases a with a | ⟨i,v⟩ <;> rcases b with b | ⟨j,u⟩
  · exact congrArg Sum.inl ((E).outerLine.symm.injective (Fin.ext (Sum.inl.inj h)))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · obtain ⟨hi,hv⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext (Fin.ext hi) ((E).outerPoint.symm.injective (Fin.ext hv)))

#eval IO.eprintln "CVY exposure: Alice key injectivity"
theorem realAliceKey_injective : Function.Injective (realAliceKey S) := by
  intro a b h
  rcases a with ⟨j,l⟩ | ⟨j,t,z⟩ <;> rcases b with ⟨j',l'⟩ | ⟨j',t',z'⟩
  · obtain ⟨hj,hl⟩ := Prod.mk.inj h
    exact congrArg Sum.inl (Prod.ext (outerCode_injective S hj)
      ((E).innerLine.symm.injective (Fin.ext (Sum.inl.inj hl))))
  · exact (Sum.inl_ne_inr (congrArg Prod.snd h)).elim
  · exact (Sum.inr_ne_inl (congrArg Prod.snd h)).elim
  · obtain ⟨hj,hr⟩ := Prod.mk.inj h
    obtain ⟨ht,hz⟩ := Prod.mk.inj (Sum.inr.inj hr)
    exact congrArg Sum.inr (Prod.ext (outerCode_injective S hj)
      (Prod.ext ((E).scalar.symm.injective (Fin.ext ht)) ((E).innerPoint.symm.injective (Fin.ext hz))))

#eval IO.eprintln "CVY exposure: Bob field key injectivity"
theorem realBobFieldKey_injective : Function.Injective (realBobFieldKey S) := by
  intro a b h
  rcases a with ⟨j,y⟩ | x <;> rcases b with ⟨j',y'⟩ | x'
  · obtain ⟨hj,hy⟩ := Prod.mk.inj (Sum.inl.inj h)
    exact congrArg Sum.inl (Prod.ext (outerCode_injective S hj)
      ((pointLabel (label M)).injective (Fin.ext hy)))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · exact congrArg Sum.inr ((pointLabel (label M)).injective (Fin.ext (Sum.inl.inj (Sum.inr.inj h))))

def realBobKey : (BobFieldQuestion F₀ n m₀ s₀ ⊕ Fin n) → BobKey
  | .inl b => realBobFieldKey S b
  | .inr i => .inr (.inr i.val)

#eval IO.eprintln "CVY exposure: Bob key injectivity"
theorem realBobKey_injective : Function.Injective (realBobKey S) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (realBobFieldKey_injective S h)
  · rcases a with ⟨j,y⟩ | x
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr (Sum.inr.inj h)).elim
  · rcases b with ⟨j,y⟩ | x
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl (Sum.inr.inj h)).elim
  · exact congrArg Sum.inr (Fin.ext (Sum.inr.inj (Sum.inr.inj h)))

def realTest : BitTest F₀ n m₀ s₀ → RawTest
  | .inl (a,b,u) => ((realAliceKey S a,realBobFieldKey S b),(wire M u,false))
  | .inr (a,i) => ((realAliceKey S a,.inr (.inr i.val)),(wire M 0,true))


end

end HaltingLCS.NativeCVYConcreteExposure

#print axioms HaltingLCS.NativeCVYConcreteExposure.realAliceKey_injective
#print axioms HaltingLCS.NativeCVYConcreteExposure.realBobKey_injective
