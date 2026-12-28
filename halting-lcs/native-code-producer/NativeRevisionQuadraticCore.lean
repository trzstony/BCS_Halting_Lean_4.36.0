import NativeQuadraticEndToEndEvidence
import NativeRevisionExactCounts

/-! Revised actual quadratic endpoint. This file has no mathematical
hypotheses from the literature: all inputs to the analytic and compiler
interfaces are supplied by the exact new emitter and the checked
parameterized selected-corner proof. Must undergo complete kernel and
source correspondence audit before release. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
open scoped BigOperators
namespace HaltingLCS.NativeRevisionQuadraticFinal

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRevisionQuadraticCompiler NativeRevisionCompilerAssembly
open NativeRevisionGenericBackend NativeRevisionExactCounts NativeLocalTemplates
open NativeQuadraticEncodedFidelity NativeQuadraticAnalytic LocalWeighted
open NativeHaltingLCSSpecification (halts Decoded Correct)
open NativeActualRootPackets (RawInput encRaw tiles marks halts_iff_periodic)
open NativeRowSyntax (FinalWord)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.DesignatedCorner

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData

def fixedCompiler (k : ℕ) : RawInput → List FinalWord :=
  compiler (Fintype.equivFin BinaryPairedPrefix.States)
    (Fintype.equivFin BinaryUniversalPrefix.Tape) k

/-- Absolute threshold fixed before the input; every larger repetition
count gives exact polynomial-time output and the revised 0.9134 gap. -/
theorem theorem_1_revised :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, CorrectOutput (fixedCompiler k) :=
  correct_from_actual_evidence (Fintype.equivFin BinaryPairedPrefix.States)
    (Fintype.equivFin BinaryUniversalPrefix.Tape)
    (NativeQuadraticEndToEndEvidence.evidence _ _)

/-- The weaker decimal in the LIN-MIP standalone revision refers to the
same function, not another degree-eight construction. -/
theorem linmip_halting :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, Correct (fixedCompiler k) := by
  obtain ⟨k₀,h₀,H⟩ := theorem_1_revised
  refine ⟨k₀,h₀,?_⟩
  intro k hk
  have h := H k hk
  refine ⟨h.1,?_⟩
  intro p
  obtain ⟨hv,N,hy,hn⟩ := h.2 p
  exact ⟨hv,N,hy,fun hp => (hn hp).trans (by norm_num)⟩

theorem all_counts_polytime (k : ℕ) :
    ComputableInPolyTime (fixedCompiler k) encRaw (encList NativeRowEmitter.finalEncoding) :=
  compiler_polytime _ _ k

/-- Actual occurrence count, including duplicates, after the common
weighted-to-uniform base compiler. -/
theorem exact_output_count (k : ℕ) (p : RawInput) :
    (fixedCompiler k p).length =
      (24 * actualBaseRows 10 (signedOutput (Fintype.equivFin BinaryPairedPrefix.States)
        (Fintype.equivFin BinaryUniversalPrefix.Tape) p)) ^ k := by
  let C := NativeQuadraticEndToEndEvidence.evidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p
  exact final_occurrence_count 10 k _ (signed_rel_short C) (signed_marker_short C) C.valid

theorem all_counts_completeness (k : ℕ) (p : RawInput) :
    (∀ row ∈ fixedCompiler k p, NativeFinalListGame.ValidEncodedRow row) ∧
    ∃ N : Nonempty (Fin (Decoded (fixedCompiler k p)).length), let _ := N
      halts p → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (fixedCompiler k p)) d) := by
  let C := NativeQuadraticEndToEndEvidence.evidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  let zₚ := z eq es p
  let F := certificate zₚ NativeCodeScopedTags.encName 10 (signed_rel_short C)
    (signed_marker_short C) C.valid C.positive
  obtain ⟨hV,N,hY⟩ := positive_backend_any (rels zₚ) (marker zₚ) (weights zₚ) C.positive
    10 k (signedOutput eq es p) (signed_rel_short C) (signed_marker_short C) C.valid F
  refine ⟨hV,N,fun hp => hY ?_⟩
  exact raw_positive C.law (wire zₚ) C.joinWire (rels zₚ) (marker zₚ)
    C.support C.marker ((halts_iff_periodic eq es p).mp hp)

/-- Weighted presentation before local LCS gadgets, on exactly the
serialized occurrence list passed to the final compiler. The output
function is itself bit-polynomial; the marked word is one positive
generator; and the separation applies to every finite nonempty
dimension, not only to a fixed matrix size. -/
theorem weighted_presentation_revised :
    ∃ δ : ℝ, 0 < δ ∧
      ComputableInPolyTime
        (z (Fintype.equivFin BinaryPairedPrefix.States)
          (Fintype.equivFin BinaryUniversalPrefix.Tape))
        encRaw NativeCodeJoinedEmitter.encOutput ∧
      ∀ p : RawInput,
      let zₚ := z (Fintype.equivFin BinaryPairedPrefix.States)
        (Fintype.equivFin BinaryUniversalPrefix.Tape) p
      (∀ i, (rels zₚ i).length ≤ 5) ∧ (marker zₚ).length = 1 ∧
      (∃ a, zₚ.2 = [(a,false)]) ∧
      (∀ i, 0 < weights zₚ i) ∧ (∑ i, weights zₚ i = 1) ∧
      (halts p → FiniteSeparation (rels zₚ) (marker zₚ)) ∧
      (¬ halts p → NativeRevisionWireTransportCore.AssignmentGap
        (rels zₚ) (marker zₚ) (weights zₚ) δ) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  refine ⟨δ,hδ,NativeQuadraticJoinedCompiler.outputData_polytime _ _,?_⟩
  intro p
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  let zₚ := z eq es p
  let C := NativeQuadraticEndToEndEvidence.evidence eq es p
  let W := toWitness C δ hSep
  have hpos : ∃ a, zₚ.2 = [(a,false)] := by
    have h := C.marker
    unfold ExactMarker at h
    have he := marker_exact zₚ
    change NativeRevisionWireTransportCore.rename (wire zₚ) (marker zₚ) = zₚ.2 at he
    change NativeRevisionWireTransportCore.rename (wire zₚ) (marker zₚ) =
      NativeRevisionWireTransportCore.rename C.joinWire (jointMarker C.law) at h
    rw [he] at h
    exact ⟨C.joinWire (.inl (.inr ⟨QuadraticSelected.markerPair manuscriptRank manuscriptRank_gt,
      C.law.markIndex⟩)), by simpa [jointMarker,publicMarker,NativeRevisionWireTransportCore.rename,
        NativeQuadraticAnalytic.rename] using h⟩
  refine ⟨rel_short C,mark_short C,hpos,C.positive,weights_total C,W.complete,?_⟩
  intro hp
  exact raw_negative_all C.law (wire zₚ) C.joinWire (rels zₚ) (marker zₚ)
    (weights zₚ) δ hSep C.marker C.expected
    (fun h => hp ((halts_iff_periodic eq es p).mpr h))

end
end HaltingLCS.NativeRevisionQuadraticFinal

#print axioms HaltingLCS.NativeRevisionQuadraticFinal.theorem_1_revised
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.linmip_halting
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.all_counts_completeness
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.exact_output_count
#print axioms HaltingLCS.NativeRevisionQuadraticFinal.weighted_presentation_revised
