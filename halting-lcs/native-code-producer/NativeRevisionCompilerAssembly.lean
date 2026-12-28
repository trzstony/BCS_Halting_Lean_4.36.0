import NativeRevisionGenericBackend
import NativeHaltingLCSStatement

/-! The exact compiler interface for the revised quadratic construction.
A presentation witness refers to the *same* executable signed input; the
analytic proof must supply the positive and negative cases for that
presentation, not an unrelated earlier compiler. The finite types may
depend on the input. -/
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeRevisionCompilerAssembly

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingGroupWitness (Word)
open NativeLocalTemplates NativeRevisionGenericBackend LocalWeighted
open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax (FinalWord)
open NativeHaltingLCSSpecification (halts Decoded)

noncomputable section

structure PresentationWitness (L : ℕ) (x : SignedInput) (P : Prop) (δ : ℝ) where
  Alphabet : Type
  Occurrence : Type
  [alphabetDecidable : DecidableEq Alphabet]
  [occurrenceDecidable : DecidableEq Occurrence]
  [alphabetFinite : Fintype Alphabet]
  [occurrenceFinite : Fintype Occurrence]
  rels : Occurrence → Word Alphabet
  marker : Word Alphabet
  weight : Occurrence → ℚ
  positiveWeight : ∀ i, 0 < weight i
  totalWeight : ∑ i, weight i = 1
  shortRelators : ∀ i, (rels i).length ≤ 5
  shortMarker : marker.length ≤ 5
  inputLength : ∀ y ∈ x.1, 2 * y.1.length ≤ L
  markerLength : 4 * x.2.length + 3 ≤ L
  massValid : ∀ y ∈ x.1, ValidMass y.2
  fidelity : BackendFidelity rels marker weight L x
  complete : P → FiniteSeparation rels marker
  sound : ¬ P → MeanSeparation rels marker weight δ

/-- The exact revised conclusion on literal encoded row lists; the
time predicate charges every row occurrence. -/
def CorrectOutput (f : RawInput → List FinalWord) : Prop :=
  ComputableInPolyTime f encRaw (encList NativeRowEmitter.finalEncoding) ∧
  ∀ p, (∀ row ∈ f p, NativeFinalListGame.ValidEncodedRow row) ∧
    ∃ N : Nonempty (Fin (Decoded (f p)).length), let _ := N
    (halts p → ∃ d, 0 < d ∧ Nonempty (Positive.LiteralSolution (Decoded (f p)) d)) ∧
    (¬ halts p → entangledValue (NativeFinalListGame.game (Decoded (f p))) ≤ (9134/10000 : ℝ))

theorem all_large_compiler_of_witness (L : ℕ) (input : RawInput → SignedInput)
    (hInput : ComputableInPolyTime input encRaw encSignedInput)
    (δ : ℝ) (hδ : 0 < δ)
    (w : ∀ p, PresentationWitness L (input p) (halts p) δ) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, CorrectOutput (compileCompactFinal L k ∘ input) := by
  obtain ⟨k₀,hk₀,H⟩ := all_large_backend δ hδ
  refine ⟨k₀,hk₀,?_⟩
  intro k hk
  refine ⟨(compileCompactFinal_polytime L k).comp hInput,?_⟩
  intro p
  let C := w p
  let : DecidableEq C.Alphabet := C.alphabetDecidable
  let : DecidableEq C.Occurrence := C.occurrenceDecidable
  let : Fintype C.Alphabet := C.alphabetFinite
  let : Fintype C.Occurrence := C.occurrenceFinite
  obtain ⟨hShape,N,hYes,hNo⟩ := H k hk C.rels C.marker C.weight
    C.positiveWeight C.totalWeight C.shortRelators C.shortMarker L (input p)
    C.inputLength C.markerLength C.massValid C.fidelity
  exact ⟨hShape,N,fun h => hYes (C.complete h),fun h => hNo (C.sound h)⟩

end
end HaltingLCS.NativeRevisionCompilerAssembly

#print axioms HaltingLCS.NativeRevisionCompilerAssembly.all_large_compiler_of_witness
