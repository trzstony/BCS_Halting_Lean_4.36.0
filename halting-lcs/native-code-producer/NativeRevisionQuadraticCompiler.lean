import NativeQuadraticJoinedCompiler
import NativeQuadraticEncodedFidelity
import NativeQuadraticAnalyticWireTransport
import NativeRevisionCompilerAssembly
import NativeActualPrefixSpecification

/-! The revised actual degree-two binary compiler. The only remaining
interface is the exact occurrence evidence from the native tagged
packet runtime. It is deliberately not filled by an unrelated prior
degree-eight result. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionQuadraticCompiler

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeActualRootPackets (RawInput encRaw tiles marks halts_iff_periodic)
open HaltingLCS.NativeCodeScopedTags (Name encName)
open HaltingLCS.NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open HaltingLCS.NativeLocalTemplates
open HaltingLCS.NativeQuadraticAnalytic
open HaltingLCS.NativeQuadraticEncodedFidelity
open HaltingLCS.NativeRevisionCompilerAssembly

noncomputable section

/-- Use a single exported equality decision for the semantic used-name
subtypes. This affects only the proof-side finite alphabet; the actual
binary encoder and executable compiler remain unchanged. -/
noncomputable instance instDecidableEqScopedName : DecidableEq Name :=
  Classical.decEq _

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

abbrev z (p : RawInput) : EncodedInput Name :=
  NativeQuadraticJoinedCompiler.outputData eq es p

-- The executable definition is large; use its verified API in semantic proofs.
attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData

def signedOutput (p : RawInput) : SignedInput := digitize encName (z eq es p)

theorem signedOutput_polytime :
    ComputableInPolyTime (signedOutput eq es) encRaw encSignedInput :=
  (digitize_polytime encName).comp (NativeQuadraticJoinedCompiler.outputData_polytime eq es)

def compiler (k : ℕ) (p : RawInput) :=
  compileCompactFinal 10 k (signedOutput eq es p)

theorem compiler_polytime (k : ℕ) :
    ComputableInPolyTime (compiler eq es k) encRaw
      (encList NativeRowEmitter.finalEncoding) :=
  (compileCompactFinal_polytime 10 k).comp (signedOutput_polytime eq es)

/-- Actual finite wire occurrence evidence: the semantic joined model
embeds in the serialized name type, not necessarily only the names which
occur. Exact mass transport allows duplicates and preserves all weights. -/
structure ActualOutputEvidence (p : RawInput) where
  law : QuadraticLiteralLaw (tiles eq es p) manuscriptRank manuscriptRank_gt (marks eq es p)
  joinWire : JointName law.registry ↪ Name
  support : ExactSupport law (wire (z eq es p)) joinWire (rels (z eq es p))
  marker : ExactMarker law (wire (z eq es p)) joinWire (marker (z eq es p))
  expected : ExactMass law (wire (z eq es p)) joinWire (rels (z eq es p)) (weights (z eq es p))
  positive : ∀ i, 0 < weights (z eq es p) i
  valid : ∀ y ∈ (digitize encName (z eq es p)).1, ValidMass y.2

variable {eq es} {p : RawInput}
variable (C : ActualOutputEvidence eq es p)
include C

theorem rel_short (i : Fin (z eq es p).1.length) :
    (rels (z eq es p) i).length ≤ 5 := by
  obtain ⟨a,ha⟩ := C.support i
  have he := congrArg List.length ha
  simp only [rename,List.length_map] at he
  rw [he]
  exact jointWord_length C.law.registry C.law.bases C.law.literal C.law.interpret a

theorem mark_short : (marker (z eq es p)).length = 1 := by
  have h := congrArg List.length C.marker
  simp only [rename,List.length_map] at h
  exact h.trans (jointMarker_length C.law)

theorem weights_total : ∑ i, weights (z eq es p) i = 1 := by
  have h := C.expected (fun _ => 1)
  simp only [mul_one, ← Rat.cast_sum] at h
  rw [jointTicketWeight_total C.law.registry C.law.bases C.law.rational] at h
  exact_mod_cast h

theorem signed_rel_short :
    ∀ y ∈ (signedOutput eq es p).1, 2 * y.1.length ≤ 10 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
  change 2 * (digitizeWord encName x.1).length ≤ 10
  rw [digitizeWord,List.length_map,← hi,← rels_length (z eq es p) i]
  exact Nat.mul_le_mul_left _ (rel_short C i)

theorem signed_marker_short : 4 * (signedOutput eq es p).2.length + 3 ≤ 10 := by
  change 4 * (digitizeWord encName (z eq es p).2).length + 3 ≤ 10
  rw [digitizeWord,List.length_map,← marker_length (z eq es p),mark_short C]
  decide

def toWitness (δ : ℝ)
    (hSep : ∀ w : QuadraticNonperiodicWitness manuscriptRank manuscriptRank_gt, δ ≤ markedDefect w) :
    PresentationWitness 10 (signedOutput eq es p) (NativeHaltingLCSSpecification.halts p) δ where
  Alphabet := Names (z eq es p)
  Occurrence := Fin (z eq es p).1.length
  alphabetDecidable := inferInstance
  occurrenceDecidable := inferInstance
  alphabetFinite := inferInstance
  occurrenceFinite := inferInstance
  rels := rels (z eq es p)
  marker := marker (z eq es p)
  weight := weights (z eq es p)
  positiveWeight := C.positive
  totalWeight := weights_total C
  shortRelators := rel_short C
  shortMarker := (mark_short C).le.trans (by decide)
  inputLength := signed_rel_short C
  markerLength := signed_marker_short C
  massValid := C.valid
  fidelity := certificate (z eq es p) encName 10 (signed_rel_short C)
    (signed_marker_short C) C.valid C.positive
  complete hp := raw_positive C.law (wire (z eq es p)) C.joinWire
    (rels (z eq es p)) (marker (z eq es p)) C.support C.marker ((halts_iff_periodic eq es p).mp hp)
  sound hp := raw_negative C.law (wire (z eq es p)) C.joinWire
    (rels (z eq es p)) (marker (z eq es p)) (weights (z eq es p)) δ hSep C.marker C.expected
    (fun h => hp ((halts_iff_periodic eq es p).mpr h))

omit C in
theorem correct_from_actual_evidence
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)
    (H : ∀ p, ActualOutputEvidence eq es p) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, CorrectOutput (compiler eq es k) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  exact all_large_compiler_of_witness 10 (signedOutput eq es) (signedOutput_polytime eq es)
    δ hδ (fun p => toWitness (H p) δ hSep)

end
end HaltingLCS.NativeRevisionQuadraticCompiler

#print axioms HaltingLCS.NativeRevisionQuadraticCompiler.compiler_polytime
#print axioms HaltingLCS.NativeRevisionQuadraticCompiler.correct_from_actual_evidence
