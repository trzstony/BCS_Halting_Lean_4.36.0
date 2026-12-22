import NativeKernelDrawFaithful
import NativeCVYFullPacketLaw

/-! Native comparison packets for an arbitrary standalone ordered law on
bits. Zero-weight bits still have their designated public question listed;
the packet list retains the original law, without smoothing. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open Turing.MultiTapeTM ComputableInPolyTime
open NativeRootMassArithmetic (Fraction encFrac)
open NativeCVYDrawOccurrences (PointMass encPointMass)
open NativeCVYDensePackets (densePackets densePackets_polytime encDense)
open NativeKernelDraws (weightedNames weightedNames_polytime)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeCVYPackets (bobBitID)
open NativeCodeFourierTickets (Packet encPacket)
open NativeCVYFullPacketLaw (PacketCore packetCore compileTestCore)
open scoped BigOperators

abbrev Output := List ℕ × List Packet
def encOutput : Output ↪ List Bool := encPair (encList encNat) (encList encPacket)

def compile (w : List Fraction) : Output :=
  ((List.range w.length).map bobBitID,densePackets (w.length,weightedNames w))

section Producer
attribute [local irreducible] densePackets weightedNames bobBitID
set_option maxHeartbeats 0

theorem emitDesignated_polytime :
    ComputableInPolyTime (fun w : List Fraction => (List.range w.length).map bobBitID)
      (encList encFrac) (encList encNat) :=
  (ComputableInPolyTime.map
    (NativeCVYPackets.bobBitID_polytime.comp unary_to_binary)).comp (range.comp (length_list encFrac))

theorem emitPackets_polytime :
    ComputableInPolyTime (fun w : List Fraction => densePackets (w.length,weightedNames w))
      (encList encFrac) (encList encPacket) :=
  densePackets_polytime.comp ((length_list encFrac).prod weightedNames_polytime)

theorem compile_polytime : ComputableInPolyTime compile (encList encFrac) encOutput := by
  unfold compile encOutput
  exact emitDesignated_polytime.prod emitPackets_polytime

end Producer

theorem designated_get (w : List Fraction) (i : Fin w.length) :
    (compile w).1[i.val]'(by simp [compile,i.isLt]) = bobBitID i.val := by
  simp only [compile,List.getElem_map,List.getElem_range]

noncomputable section

theorem points_exact {n : ℕ} (w : Fin n → Fraction) (ξ : PMF (Fin n))
    (h : ∀ i, mass (w i) = (ξ i).toReal) (f : ℕ → ℝ) :
    expectation (weightedNames (List.ofFn w)) f = bitRealExpect ξ (fun i => f i.val) := by
  rw [NativeKernelDrawFaithful.weightedNames_exact]
  simp only [expectation,List.map_ofFn,List.sum_ofFn,Function.comp_apply,bitRealExpect,h]

open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open NativeConcreteKernel (K)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptDim manuscriptFieldBits manuscriptDim_pos)
open NativeCVYDenseLocations (concreteLocations)
open NativeCVYConcreteExposure (realTest)
open NativeCVYTestExposure (reparamTest)
open NativeCVYDrawTransport (actualReparam drawFrom)
open NativeCVYIndexedLaw (weightedOuter)

attribute [local instance] NativeConcreteKernel.nativeFintype
  NativeConcreteKernel.nativeDecEq NativeCVYDrawTransport.nativeCharP

section DrawLaw
open NativeCVYDrawTransport NativeCVYInnerLineTransport NativeCVYProbeTransport
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

theorem drawFrom_weighted (ξ : PMF (Fin k)) (hm : 0 < m) (hs : 0 < s) :
    drawFrom (F := F) (weightedOuter ξ hm) hs = Weighted.drawLaw ξ hm hs := by
  unfold drawFrom Weighted.drawLaw
  change (weightedOuter ξ hm).bind _ = (weightedOuter ξ hm).bind _
  let _ := LocalVerifierSampler.line_nonempty (F := F) hs
  apply congrArg ((weightedOuter ξ hm).bind)
  funext j
  apply congrArg ((bitUniform Bool).bind)
  funext b
  cases b
  · simp only [Bool.false_eq_true, ite_false, probeBranch, PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply congrArg ((probeParameterLaw j).bind)
    funext t
    apply congrArg ((bitUniform (Point F s)).bind)
    funext z
    rw [optionLaw, PMF.map_bind]
    apply congrArg ((bitUniform Bool).bind)
    funext c
    cases c
    · simp only [Bool.false_eq_true, ite_false, PMF.pure_map]
    · simp only [ite_true, PMF.map_comp]
      rfl
  · simp only [ite_true, ordinaryPairLaw, PMF.map_bind, PMF.map_comp]
    rfl
end DrawLaw

variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨S.degree⟩

theorem exactLaw (w : Fin n → Fraction) (ξ : PMF (Fin n))
    (h : ∀ i, mass (w i) = (ξ i).toReal) (f : PacketCore → ℝ) :
    expectation (((compile (List.ofFn w)).2).map (fun q => (packetCore q,q.2.2.2))) f =
      bitRealExpect ((drawFrom (weightedOuter (F := K M) ξ (manuscriptDim_pos (n,false)))
        (manuscriptDim_pos (n,true))).map
        (testForDraw (concreteLocations M : Fin n → Point (K M) (manuscriptDim (n,false)))))
        (f ∘ compileTestCore (n := n) ∘ realTest S ∘ reparamTest M (actualReparam M)) := by
  simp only [compile,List.length_ofFn]
  exact NativeCVYFullPacketLaw.densePackets_exactLaw S (weightedNames (List.ofFn w)) ξ
    (points_exact w ξ h) f

end
end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.compile_polytime
#print axioms HaltingLCS.NativeStandaloneCVY.designated_get
#print axioms HaltingLCS.NativeStandaloneCVY.points_exact
#print axioms HaltingLCS.NativeStandaloneCVY.exactLaw
