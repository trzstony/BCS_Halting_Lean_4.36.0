import NativeGeneralComparisonCatalogueAndMasks
import NativeCVYConcreteKeys

/-! Actual public chart keys. CVY Alice keys are even, short/kernel
Alice keys are odd, and the original Bob bit keys use exactly the same
numeric encoding in both branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSCodeView
open NativeConcreteKernel (K)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYConcreteExposure (realAliceKey realAliceKey_injective realBobKey
  realBobKey_injective realTest)
open NativeCVYPackets (aliceID aliceID_injective bobID bobID_injective bobBitID)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => bitOuterDim n
local notation "s₀" => bitInnerDim n

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

variable {R : Type} (viewCode : R ↪ ℕ)

def actualLeftCode : AQuestion F₀ n m₀ s₀ R ↪ ℕ where
  toFun
    | .inl a => 2 * aliceID (realAliceKey P a)
    | .inr r => 2 * viewCode r + 1
  inj' := by
    rintro (a|r) (b|s) h
    · change 2 * aliceID (realAliceKey P a) = 2 * aliceID (realAliceKey P b) at h
      have he : aliceID (realAliceKey P a) = aliceID (realAliceKey P b) := by omega
      exact congrArg Sum.inl ((realAliceKey_injective P) (aliceID_injective he))
    · change 2 * aliceID (realAliceKey P a) = 2 * viewCode s + 1 at h
      omega
    · change 2 * viewCode r + 1 = 2 * aliceID (realAliceKey P b) at h
      omega
    · change 2 * viewCode r + 1 = 2 * viewCode s + 1 at h
      exact congrArg Sum.inr (viewCode.injective (by omega))

def actualRightCode : BobQuestion F₀ n m₀ s₀ ↪ ℕ :=
  ⟨bobID ∘ realBobKey P, bobID_injective.comp (realBobKey_injective P)⟩

theorem actualRightCode_bit (i : Fin n) : actualRightCode P (.inr i) = bobBitID i.val := rfl

variable {V : Views n R}

theorem actualCVYCore_names (t : BitTest F₀ n m₀ s₀) :
    (actualLeftCode P viewCode (combinedAlice V (.inl t)),
      actualRightCode P (combinedBob V (.inl t))) =
      (2 * aliceID (realTest P t).1.1,bobID (realTest P t).1.2) := by
  rcases t with ⟨a,b,u⟩ | ⟨a,i⟩ <;> rfl

theorem actualBitTag_name (C : Chart F₀ s₀ V) (i : Fin n) :
    nameWire C (actualLeftCode P viewCode) (actualRightCode P) (bitTag C m₀ i) =
      (true,bobBitID i.val,[true]) := by
  rw [nameWire_bitTag,actualRightCode_bit]

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.actualLeftCode
#print axioms HaltingLCS.NativeGeneralComparison.actualCVYCore_names
#print axioms HaltingLCS.NativeGeneralComparison.actualBitTag_name
