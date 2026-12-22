import NativeGeneralComparisonConcreteCore
import NativeGeneralComparisonShortExpectation
import NativeGeneralComparisonCVYLaw

/-! Compose the exact occurrence-level field and nested-view packet
laws with the typed matrices and one common numeric key namespace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCSCodeView (Views CombinedTest combinedLaw)
open NativeConcreteKernel (K)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYHonestState (actualGeom)
open NativeCVYDrawTransport (actualReparam)
open NativeCVYTestExposure (reparamTest)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYDensePackets (densePackets)
open NativeCVYConcreteExposure (realTest)
open NativeCVYInventory (maskBudget)
open NativeCVYDrawOccurrences (PointMass)
open NativeCVYOccurrenceLaw (expectation)
open NativeCVYPackets (bobBitID)
open NativeLegalViewPackets (CoefficientView)
open NativeOrderedViewFidelity (Witness)
open NativeActualComparisonChart (chart)
open NativeKernelPacketTable (halfCVY shortPackets)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open scoped BigOperators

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
local notation "core" => fun t => typedPacketCore C AID BID (nativeBudget P V views t) t

theorem actualShortCore_expectation (vs : List CoefficientView) (p : PMF R)
    (hViews : ∀ r, viewCode r = (views r).2.1)
    (hLaw : ∀ a : CoefficientView → ℝ, expectation (vs.map (fun v => (v,v.2.2.2.2))) a =
      bitRealExpect p (a ∘ views))
    (f : PacketCore → ℝ) :
    coreExpectation (shortPackets bobBitID vs) f =
      bitRealExpect p (fun r => 𝔼 j : Fin (V.width r), f (core (.inr ⟨r,j⟩))) / 2 := by
  change expectation ((shortPackets bobBitID vs).map (fun p => (shortCore p,p.2.2.2))) f = _
  rw [short_packets_expectation,hLaw]
  congr 1
  apply congrArg (bitRealExpect p)
  funext r
  refine Fintype.expect_equiv (finCongr (w r).size_eq) _ _ ?_
  intro j
  exact congrArg f (actualShortCore_typed P V viewCode views w hw he r j (hViews r))

theorem actualPacketCore_expectation (vs : List CoefficientView) (points : List PointMass)
    (p : PMF R) (ξ : PMF (Fin n))
    (hViews : ∀ r, viewCode r = (views r).2.1)
    (hViewsLaw : ∀ a : CoefficientView → ℝ, expectation (vs.map (fun v => (v,v.2.2.2.2))) a =
      bitRealExpect p (a ∘ views))
    (hPointLaw : ∀ a : ℕ → ℝ, expectation points a = bitRealExpect ξ (fun j => a j.val))
    (f : PacketCore → ℝ) :
    coreExpectation ((densePackets (n,points)).map halfCVY ++ shortPackets bobBitID vs) f =
      bitRealExpect ((combinedLaw V p ξ (concreteLocations M) (bitOuterDim_pos n) (bitInnerDim_pos n)).map
        (reparamCombined (V := V) M (actualReparam M))) (f ∘ core) := by
  let pre : BitTest F₀ n m₀ s₀ → PacketCore :=
    NativeCVYFullPacketLaw.compileTestCore (n := n) ∘ realTest P ∘ reparamTest M (actualReparam M)
  refine combine_core_expectations M (V := V) (actualReparam M) p ξ (concreteLocations M)
    (bitOuterDim_pos n) (bitInnerDim_pos n) _ _ pre core ?_ ?_ ?_ f
  · intro t
    change doubleAlice (actualUnscaledCVYCore n (realTest P (reparamTest M (actualReparam M) t))) = _
    exact actualCVYCore_typed P V viewCode views w hw he _
  · intro a
    exact densePackets_weighted_testLaw P points ξ hPointLaw a
  · exact actualShortCore_expectation P V viewCode views w hw he vs p hViews hViewsLaw

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.actualShortCore_expectation
#print axioms HaltingLCS.NativeGeneralComparison.actualPacketCore_expectation
