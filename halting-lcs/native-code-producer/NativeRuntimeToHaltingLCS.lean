import NativeHaltingLCSRuntime
import NativeHaltingLCSStatement
import NativeActualPrefixSpecification
import NativeNumericOccurrenceProof
import NativeCompactPeriodicConsequences
import NativeCompactTaggedDigitization

/-! Final downstream assembly. Its remaining interface is an exact
native occurrence calculation, not a game-value or halting assumption.
The unconditional theorem must discharge that interface from the
actual packet generation. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeHaltingLCSSpecification

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeBasisParametricJoint HaltingLCS.NativeActualRootPackets
open HaltingLCS.NativeLocalTemplates
open HaltingLCS.NativeCodeScopedTags (Name encName)
open HaltingLCS.NativeCodeWeightedJoin (renameWord)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.NativeFinalListGame (decode)
open HaltingLCS.NativeHaltingLCSRuntime (compiler compiler_polytime)
open HaltingLCS.LocalWeighted.Rename (signedName)

noncomputable section

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

def outputData (p : RawInput) : NativeCodeWeightedJoin.EncodedInput Name :=
  fromPaired eq es NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue p

attribute [local irreducible] outputData tiles marks

set_option genInjectivity false in
structure RuntimeEvidence (p : RawInput) where
  law : NativeLiteralLaw (tiles eq es p) manuscriptRank manuscriptRank_gt (marks eq es p)
  encode : JointName law.registry ↪ Name
  listLaw : NumericLawEvidence law encode (outputData eq es p).1
  marker : renameWord encode (nativeMarker law) = (outputData eq es p).2

abbrev SignedOutput (p : RawInput) := digitize encName (outputData eq es p)

private theorem compiler_apply (k : ℕ) (p : RawInput) :
    compiler eq es 10 k p = compileCompactFinal 10 k (SignedOutput eq es p) := by
  simp only [compiler, NativeRootPacketsToLCS.compile, compileEncodedCompactFinal,
    SignedOutput, outputData]

variable {eq es} {p : RawInput} (C : RuntimeEvidence eq es p)

include C in
theorem outputWords_short :
    ∀ y ∈ (SignedOutput eq es p).1, 2 * y.1.length ≤ 10 := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have hh := C.listLaw.length_le hz
  change 2 * (digitizeWord encName z.1).length ≤ 10
  rw [digitizeWord,List.length_map]
  omega

include C in
theorem outputMarker_short :
    4 * (SignedOutput eq es p).2.length + 3 ≤ 10 := by
  change 4 * (digitizeWord encName (outputData eq es p).2).length + 3 ≤ 10
  rw [digitizeWord,List.length_map,← C.marker,renameWord,List.length_map,nativeMarker_length]
  decide

include C in
theorem outputMass_valid : ∀ y ∈ (SignedOutput eq es p).1, ValidMass y.2 := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact C.listLaw.validMass hz

abbrev evidencePacket := numericPacket C.law C.encode (outputData eq es p).1 C.listLaw

private def fidelityFromEvidence {T : Wang.TileSet} {r : ℕ} {hrank : 4 < r}
    {mk : Finset (Fin T.length)} (A : NativeLiteralLaw T r hrank mk)
    (wire : JointName A.registry ↪ Name) (x : NativeCodeWeightedJoin.EncodedInput Name)
    (H : NumericLawEvidence A wire x.1) (Hmark : renameWord wire (nativeMarker A) = x.2)
    (Hshort : ∀ y ∈ (digitize encName x).1, 2 * y.1.length ≤ 10)
    (Hmarkshort : 4 * (digitize encName x).2.length + 3 ≤ 10)
    (Hvalid : ∀ y ∈ (digitize encName x).1, ValidMass y.2) :
    NativeSemanticCompactFidelity A (numericPacket A wire x.1 H) 10 (digitize encName x) := by
  letI : DecidableEq (JointName A.registry) := Classical.decEq _
  let P : NativeOccurrencePacket A := numericPacket A wire x.1 H
  let E : Fin P.count ≃ Fin x.1.length := finCongr (numericPacket_count A wire x.1 H)
  have hr (i : Fin P.count) :
      (nativePresentationWord A P i).map (signedName wire) = (x.1.get (E i)).1 := by
    change renameWord wire (nativePresentationWord A P i) = (x.1.get (E i)).1
    exact (numericPacket_at A wire x.1 H i).1
  have hw (i : Fin P.count) :
      nativePresentationWeight A P i = ratMass (x.1.get (E i)).2 :=
    (numericPacket_at A wire x.1 H i).2
  exact nativeEncodedCompactWeightedFidelity wire encName x (nativePresentationWord A P)
    (nativeMarker A) (nativePresentationWeight A P) E hr Hmark hw 10 Hshort Hmarkshort
    Hvalid (nativePresentationWeight_pos A P)

def outputFidelity :
    NativeSemanticCompactFidelity C.law (evidencePacket C) 10 (SignedOutput eq es p) :=
  fidelityFromEvidence C.law C.encode (outputData eq es p) C.listLaw C.marker
    (outputWords_short C) (outputMarker_short C) (outputMass_valid C)

theorem compiler_correct_of_runtimeEvidence (eq : BinaryPairedPrefix.States ≃ Fin nq)
    (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (h : ∀ p, RuntimeEvidence eq es p) :
    ∃ k, 0 < k ∧ Correct (compiler eq es 10 k) := by
  obtain ⟨k,hk,hSem⟩ := compactLiteralPeriodic_ofFidelity
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
    (actual_rounded_periodic_transfer manuscriptRank manuscriptRank_gt)
  refine ⟨k,hk,compiler_polytime eq es 10 k,?_⟩
  intro p
  rw [compiler_apply]
  let C := h p
  let P := evidencePacket C
  let x := SignedOutput eq es p
  let F := outputFidelity C
  have hShape := compactLiteralShape_ofFidelity C.law P 10 k x
    (outputWords_short C) (outputMarker_short C) (outputMass_valid C) F
  have hSem' := hSem C.law P 10 x (outputWords_short C) (outputMarker_short C)
    (outputMass_valid C) F
  obtain ⟨N,hYes,hNo⟩ := hSem'
  refine ⟨hShape.2,N,?_,?_⟩
  · exact fun hp => hYes ((halts_iff_periodic eq es p).mp hp)
  · exact fun hn => hNo (fun ht => hn ((halts_iff_periodic eq es p).mpr ht))

/-- Remove the bookkeeping equivalences once the actual registry proof
has been instantiated. These equivalences describe the one fixed source
interpreter and do not depend on either part of its input. -/
theorem exists_compiler_of_runtimeEvidence
    (h : ∀ {nq ns : ℕ} (eq : BinaryPairedPrefix.States ≃ Fin nq)
      (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput), RuntimeEvidence eq es p) :
    ∃ f : RawInput → List HaltingLCS.NativeRowSyntax.FinalWord, Correct f := by
  classical
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  obtain ⟨k,_,hk⟩ := compiler_correct_of_runtimeEvidence eq es (h eq es)
  exact ⟨compiler eq es 10 k,hk⟩

end
end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.compiler_correct_of_runtimeEvidence
#print axioms HaltingLCS.NativeHaltingLCSSpecification.exists_compiler_of_runtimeEvidence
