import NativeRevisionQuadraticCore
import NativeCorollaryBaseSerializer
import NativeCorollaryCompactBound

/-! The unamplified three-variable system produced by the very same
revised quadratic packet. No substitute old degree-eight compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeRevisionUnamplified

open NativeOrderedEmitter (originalWeightedRows)
open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeActualRootPackets (RawInput encRaw)
open NativeRowSyntax NativeRowEmitter NativeLocalTemplates NativePackedActive
open SortedBaseRows ExplicitCompiler LocalWeighted ConcreteBaseLayout
open NativeRevisionGenericBackend NativeRevisionCompilerAssembly
open NativeRevisionQuadraticCompiler NativeQuadraticAnalytic
open NativeCorollaryCommunication
open NativeHaltingLCSSpecification (halts)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData

inductive BasePromise (out : Array BaseRow) (B : ℕ) (gap : ℝ) (yes : Prop) : Prop
  | intro (fit : Fits out B) (sorted : Sorted out)
      (N : Nonempty (Fin out.size)) :
      (yes → ∃ d, 0 < d ∧ Nonempty (BaseGame.OperatorSolution
        (ConcreteBaseLayout.layout out B fit sorted) d)) →
      (let _ := N; ¬ yes → entangledValue (BaseGame.game
        (ConcreteBaseLayout.layout out B fit sorted)) ≤ 1-gap) →
      BasePromise out B gap yes

theorem base_of_witness {L : ℕ} {x : SignedInput} {P : Prop}
    {δ : ℝ} (hδ : 0 < δ) (C : PresentationWitness L x P δ) :
    BasePromise (sortAll (baseArray (compileCompactBase L x))) (alphabetSize L x)
      (localGap (uniformBound 5) δ / 2) P := by
  classical
  let : DecidableEq C.Alphabet := C.alphabetDecidable
  let : DecidableEq C.Occurrence := C.occurrenceDecidable
  let : Fintype C.Alphabet := C.alphabetFinite
  let : Fintype C.Occurrence := C.occurrenceFinite
  let raw := literalCopyArray (originalWeightedRows (compactRows (compileSigned L x)))
  let c := sortAll raw
  let B := (usedNames (compileSigned L x)).length
  let hn := uniformRowNonempty C.rels C.marker C.weight C.positiveWeight
  let _ : Nonempty (uniformRow C.rels C.marker C.weight) := hn
  let G : ActiveFidelity (uniformLayout C.rels C.marker C.weight) c B := C.fidelity.copiedActive
  let hc : Nonempty (Fin c.size) := ⟨G.rowEquiv.symm (Classical.choice hn)⟩
  let _ := hc
  have er : baseArray (compileCompactBase L x) = raw :=
    compileCompactBase_exact L x C.inputLength C.markerLength C.massValid
  have eb : alphabetSize L x = B := by
    unfold alphabetSize B
    rw [compileSignedDirect_eq]
  rw [er, eb]
  refine BasePromise.intro G.fit G.sorted hc ?_ ?_
  · intro hp
    obtain ⟨Q,hQ,hFin,f,hR,hMark⟩ := C.complete hp
    let : Group Q := hQ
    let : Finite Q := hFin
    obtain ⟨d,hd,⟨O⟩⟩ := quotient_uniform_operator_solution C.rels C.marker C.weight f hR hMark
    exact ⟨d,hd,⟨HaltingLCS.Positive.renameOperator _ _ G.rowEquiv G.nameEmbedding
      G.support_eq G.rhs_eq O⟩⟩
  · intro _ hp
    exact G.value_le.trans ((local_uniform_soundness C.rels C.marker C.weight
      C.positiveWeight C.totalWeight δ hδ (C.sound hp) 5 C.shortRelators C.shortMarker).2.2)

abbrev fixedSigned := signedOutput (Fintype.equivFin BinaryPairedPrefix.States)
  (Fintype.equivFin BinaryUniversalPrefix.Tape)

def unamplifiedCompiler (p : RawInput) : Table := compileCompactBase 10 (fixedSigned p)

theorem unamplifiedCompiler_polytime :
    ComputableInPolyTime unamplifiedCompiler encRaw tableEncoding :=
  (compileCompactBase_polytime 10).comp (signedOutput_polytime _ _)

theorem unamplifiedCompiler_correct :
    ∃ gap : ℝ, 0 < gap ∧ ∀ p : RawInput,
      BasePromise (sortAll (baseArray (unamplifiedCompiler p)))
        (alphabetSize 10 (fixedSigned p)) gap (halts p) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  refine ⟨localGap (uniformBound 5) δ / 2,
    div_pos (localGap_pos _ (uniformBound_positive 5) δ hδ) (by norm_num),?_⟩
  intro p
  let C := NativeQuadraticEndToEndEvidence.evidence
    (Fintype.equivFin BinaryPairedPrefix.States) (Fintype.equivFin BinaryUniversalPrefix.Tape) p
  exact base_of_witness hδ (toWitness C δ hSep)

theorem cor_algorithm :
    ∃ f : RawInput → Table, ComputableInPolyTime f encRaw tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ p,
        BasePromise (sortAll (baseArray (f p))) (alphabetSize 10 (fixedSigned p)) gap (halts p) :=
  ⟨unamplifiedCompiler,unamplifiedCompiler_polytime,unamplifiedCompiler_correct⟩

end
end HaltingLCS.NativeRevisionUnamplified

#print axioms HaltingLCS.NativeRevisionUnamplified.base_of_witness
#print axioms HaltingLCS.NativeRevisionUnamplified.cor_algorithm
