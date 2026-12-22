import NativeGeneralComparisonActualModel
import NativeGeneralComparisonReadyOccurrences

/-! The exact emitted Fourier ticket list has total mass one. This is the
constant-one instance of the emitted word-cost identity. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option profiler true
set_option maxRecDepth 6000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY.Weighted
open NativeCodeFourierTickets (forTable)
open NativeCVYOccurrenceLaw (mass)

open CVY
open HaltingLCSCodeView (Views CombinedTest combinedLaw mixedLaw)
open NativeActualComparisonChart (chart)
open NativeConcreteKernel (K)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYDrawTransport (actualReparam)
open NativeCompleteHonestCatalogue (Ready emit)
open NativeOrderedViewFidelity (Witness)
open NativeLegalViewPackets (CoefficientView)
open NativeCodeFourierTickets (Packet)
open NativeCodeFourierWords (Mask)
open NativeCVYOccurrenceLaw (expectation)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n l : ℕ} (P : Selected n)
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

variable (x : Ready)
variable (qInput : Fin l → Fin n)
variable (μ : PMF (Fin l))
variable (p : PMF R)
variable (ps : List Packet)
variable (budget : CombinedTest V (K P.modulus) (bitOuterDim n) (bitInnerDim n) → ℕ)
variable (hPacketCoverage : ∀ q ∈ ps,
      2 ^ NativeCodeMaskDraws.totalWidth q.2.1 ≤ q.2.1.1 ∧
      q.2.2.1.1.length = q.2.1.2.2.1 ∧ q.2.2.1.2.length = q.2.1.2.2.2 ∧
      (∀ z : Mask, z.length = q.2.1.2.2.1 → z.any id = true → (false,q.1.1,z) ∈ (emit x).1) ∧
      (∀ z : Mask, z.length = q.2.1.2.2.2 → z.any id = true → (true,q.1.2,z) ∈ (emit x).1))
variable (hCore : ∀ f : PacketCore → ℝ, expectation (ps.map (fun u => (getCore u,u.2.2.2))) f =
      bitRealExpect ((combinedLaw V p (mixedLaw V p qInput μ) (concreteLocations P.modulus)
        (bitOuterDim_pos n) (bitInnerDim_pos n)).map
        (reparamCombined (V := V) P.modulus (actualReparam P.modulus)))
          (fun t => f (typedPacketCore (chart P.modulus V (bitInnerDim n) views w hw he)
            (actualLeftCode P viewCode) (actualRightCode P) (budget t) t)))

include hCore hPacketCoverage in
theorem readyModel_ticketTotal : ((forTable ps).map (fun a => mass a.2)).sum = 1 := by
  let δ := (combinedLaw V p (mixedLaw V p qInput μ) (concreteLocations M)
    (bitOuterDim_pos n) (bitInnerDim_pos n)).map (reparamCombined (V := V) M (actualReparam M))
  have h := forTable_chart_word_cost C AID BID ps δ budget hCore
    (fun q hq => (hPacketCoverage q hq).1)
  simpa only [expectation,mul_one,realExpect_const] using h (fun _ => 1)

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.readyModel_ticketTotal
