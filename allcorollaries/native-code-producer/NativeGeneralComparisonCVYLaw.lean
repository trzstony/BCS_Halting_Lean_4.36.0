import NativeCVYFullPacketLaw
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitLaw

/-! Identify the packet producer's canonical private draw law with the
weighted CVY test law used in the comparison analysis. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY
open NativeCVYInnerLineTransport (ordinaryPairLaw)
open NativeCVYDrawTransport (drawFrom optionLaw probeBranch actualReparam)
open NativeCVYTestExposure (reparamTest)
open NativeCVYIndexedLaw (weightedOuter)
open NativeCVYOccurrenceLaw (expectation)
open NativeCVYDensePackets (densePackets)
open NativeCVYDrawOccurrences (PointMass)
open NativeCVYFullPacketLaw (PacketCore packetCore compileTestCore densePackets_exactLaw)
open NativeCVYGeometryExact (Selected)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYConcreteExposure (realTest)
open NativeCVYLines (manuscriptFieldBits)
open NativeConcreteKernel (K)
open ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

theorem drawFrom_weighted {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}
    (μ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s) :
    drawFrom (weightedOuter (F := F) μ hm) hs = Weighted.drawLaw μ hm hs := by
  unfold drawFrom Weighted.drawLaw
  let _ := LocalVerifierSampler.line_nonempty (F := F) hs
  change (Weighted.outerLaw μ hm).bind _ = _
  apply congrArg ((Weighted.outerLaw μ hm).bind)
  funext j
  apply congrArg ((bitUniform Bool).bind)
  funext b
  cases b
  · simp only [Bool.false_eq_true,ite_false,probeBranch,PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg ((probeParameterLaw j).bind)
    funext t
    apply congrArg ((bitUniform (Point F s)).bind)
    funext z
    rw [optionLaw,PMF.map_bind]
    apply congrArg ((bitUniform Bool).bind)
    funext c
    cases c
    · simp only [Bool.false_eq_true,ite_false,PMF.pure_map]
    · simp only [ite_true,PMF.map_comp]
      rfl
  · simp only [ite_true,ordinaryPairLaw,PMF.map_bind,PMF.map_comp]
    rfl

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => bitOuterDim n
local notation "s₀" => bitInnerDim n

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

theorem densePackets_weighted_testLaw (ps : List PointMass) (μ : PMF (Fin n))
    (hμ : ∀ f : ℕ → ℝ, expectation ps f = bitRealExpect μ (fun i => f i.val))
    (f : PacketCore → ℝ) :
    expectation ((densePackets (n,ps)).map (fun q => (packetCore q,q.2.2.2))) f =
      bitRealExpect (Weighted.testLaw μ (concreteLocations M : Fin n → Point F₀ m₀)
        (bitOuterDim_pos n) (bitInnerDim_pos n))
        (f ∘ compileTestCore (n := n) ∘ realTest P ∘ reparamTest M (actualReparam M)) := by
  rw [densePackets_exactLaw P ps μ hμ f,Weighted.testLaw]
  rw [drawFrom_weighted]
  rfl

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.drawFrom_weighted
#print axioms HaltingLCS.NativeGeneralComparison.densePackets_weighted_testLaw
