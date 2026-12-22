import NativeGeneralComparisonTypedPacketCost
import NativeGeneralComparisonCombinedCore
import NativeGeneralComparisonActualKeys
import NativeCVYHonestState

/-! Use the checked chart column identities on the exact public CVY and
short-view packet cores. The observer core below is definitionally the
existing producer's CVY core mapper, before its half-weighted rekey. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY HaltingLCSCodeView
open NativeConcreteKernel (K wire)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYHonestState (actualGeom actualGeom_field actualGeom_innerDim)
open NativeCVYConcreteExposure (realAliceKey realBobFieldKey realTest)
open NativeCVYExposureGeometry (fieldParams innerDim)
open NativeCVYPackets (RawTest aliceID bobID bobBitID)
open NativeCVYInventory (maskBudget)
open NativeCVYComparisonMaps (makePacket)
open NativeActualComparisonChart (chart basis scalar_packet bit_packet legal_packet_rekey)
open NativeLegalViewPackets (CoefficientView viewPacket computeView)
open NativeOrderedViewFidelity (Witness)
open NativeKernelPacketTable (questionView)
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

variable {R : Type} [Fintype R] (V : Views n R) (viewCode : R ↪ ℕ)
variable (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
variable (hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length)
variable (he : 0 < manuscriptFieldBits n)

local notation "C" => chart M V s₀ views w hw he
local notation "AID" => actualLeftCode P viewCode
local notation "BID" => actualRightCode P

def nativeBudget : CombinedTest V F₀ m₀ s₀ → ℕ
  | .inl _ => maskBudget n
  | .inr ⟨r,_⟩ => (views r).1

def actualUnscaledCVYCore (n : ℕ) (x : RawTest) : PacketCore :=
  let g := actualGeom n
  getCore (makePacket ((aliceID x.1.1,bobID x.1.2),maskBudget n,
    ((fieldParams g,x.2.1),innerDim g),x.2.2,1,1))

theorem actualCVYCore_typed (t : BitTest F₀ n m₀ s₀) :
    doubleAlice (actualUnscaledCVYCore n (realTest P t)) =
      typedPacketCore C AID BID (maskBudget n) (.inl t) := by
  rcases t with ⟨a,b,u⟩ | ⟨a,i⟩
  · change doubleAlice (getCore (makePacket
      ((aliceID (realAliceKey P a),bobID (realBobFieldKey P b)),maskBudget n,
      ((fieldParams (actualGeom n),wire M u),innerDim (actualGeom n)),false,1,1))) = _
    rw [actualGeom_field P,actualGeom_innerDim (n := n)]
    exact congrArg (doubleAlice ∘ getCore) (scalar_packet M V s₀ views w hw he a b u
      (aliceID (realAliceKey P a),bobID (realBobFieldKey P b)) (maskBudget n) (1,1))
  · change doubleAlice (getCore (makePacket
      ((aliceID (realAliceKey P a),bobBitID i.val),maskBudget n,
      ((fieldParams (actualGeom n),wire M 0),innerDim (actualGeom n)),true,1,1))) = _
    rw [actualGeom_field P,actualGeom_innerDim (n := n)]
    exact congrArg (doubleAlice ∘ getCore) (bit_packet M V s₀ views w hw he a i (0 : F₀)
      (aliceID (realAliceKey P a),bobBitID i.val) (maskBudget n) (1,1))

theorem actualShortCore_typed (r : R) (i : Fin (views r).2.2.1.length)
    (hTag : viewCode r = (views r).2.1) :
    getCore (viewPacket (computeView (questionView bobBitID (views r)),
      bobBitID ((views r).2.2.1.get i),i.val)) =
      typedPacketCore C AID BID (views r).1 (.inr ⟨r,Fin.cast (w r).size_eq i⟩) := by
  let t : CombinedTest V F₀ m₀ s₀ := .inr ⟨r,Fin.cast (w r).size_eq i⟩
  let a := 2*(views r).2.1+1
  have hb := congrArg getCore (legal_packet_rekey M V s₀ views w hw he (m := m₀) r i a bobBitID)
  have hA : a = AID (combinedAlice V t) := by
    change 2*(views r).2.1+1 = 2*viewCode r+1
    rw [hTag]
  have hB : bobBitID ((views r).2.2.1.get i) = BID (combinedBob V t) := by
    change bobBitID ((views r).2.2.1.get i) =
        BID (.inr (V.index r (Fin.cast (w r).size_eq i)))
    rw [(w r).exactIndex i,actualRightCode_bit]
  change _ = typedPacketCore C AID BID (views r).1 t
  refine hb.trans ?_
  dsimp only [getCore]
  first | (rw [hA,hB]; done) | (rw [hA,hB]; rfl)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.actualCVYCore_typed
#print axioms HaltingLCS.NativeGeneralComparison.actualShortCore_typed
