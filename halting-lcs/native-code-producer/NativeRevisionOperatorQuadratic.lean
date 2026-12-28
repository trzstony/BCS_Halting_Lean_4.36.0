import NativeRevisionOperatorActive
import NativeRevisionUnamplified
import NativeQuadraticEndToEndEvidence
import NativeRevisionWireTransportCore
import NativeOrderedEmitter
import NativeExplicitTableHalting

/-! The operator theorem uses the actual revised quadratic compiler's
unamplified three-variable output. Its soundness is the exact reflection
defect for every common finite-dimensional reflection assignment, not
a conclusion about game strategies. Sorting is the executable row-wise
sort of this very output, and the transition-table interface uses the
same fixed interpreter as the revised game theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open HaltingLCS.NativeOrderedEmitter (originalWeightedRows)
open scoped BigOperators
namespace HaltingLCS.NativeRevisionOperator

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.BCSHalting
open NativeActualRootPackets (RawInput encRaw halts_iff_periodic)
open NativeHaltingLCSSpecification (halts)
open NativeRowSyntax NativeRowEmitter NativeLocalTemplates NativePackedActive
open SortedBaseRows ExplicitCompiler LocalWeighted
open NativeRevisionUnamplified NativeRevisionQuadraticCompiler NativeQuadraticEncodedFidelity
open NativeQuadraticAnalytic
open NativeRevisionCompilerAssembly (PresentationWitness)
open NativeCodeScopedTags (encName)
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)

noncomputable section
attribute [local irreducible] NativeQuadraticJoinedCompiler.outputData

/-- The exact local operator compiler applied to any faithful presentation
witness; its negative bound is for arbitrary finite-dimensional assignments. -/
theorem operator_of_witness {L : ℕ} {x : SignedInput} {P : Prop}
    {δ : ℝ} (hδ : 0 < δ) (C : PresentationWitness L x P δ)
    (hGap : let _ : Fintype C.Occurrence := C.occurrenceFinite
      ¬ P → NativeRevisionWireTransportCore.AssignmentGap C.rels C.marker C.weight δ) :
    OperatorPromise (sortAll (baseArray (compileCompactBase L x)))
      (min (δ / 2) (1 / 16) / (8 * (uniformBound 5 : ℝ)^3)) P := by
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
  have er : baseArray (compileCompactBase L x) = raw :=
    compileCompactBase_exact L x C.inputLength C.markerLength C.massValid
  rw [er]
  refine active_operator_promise C.rels C.marker C.weight C.positiveWeight c B
    G.fit G.sorted G.rowEquiv G.nameEmbedding G.support_eq G.rhs_eq
    C.totalWeight δ hδ P C.shortRelators C.shortMarker ?_ ?_
  · intro hp
    obtain ⟨Q,hQ,hFin,f,hR,hMark⟩ := C.complete hp
    let : Group Q := hQ
    let : Finite Q := hFin
    exact quotient_uniform_operator_solution C.rels C.marker C.weight f hR hMark
  · intro hp D _ _ _ u hu
    exact hGap hp u hu

/-- Actual revised runtime, with exact source law and arbitrary-dimensional soundness. -/
theorem quadratic_operator_correct :
    ∃ gap : ℝ, 0 < gap ∧ ∀ p : RawInput,
      OperatorPromise (sortAll (baseArray (unamplifiedCompiler p))) gap (halts p) := by
  obtain ⟨δ,hδ,hSep⟩ := uniform_quadratic_separation
    (show 10^(12 : ℕ) ≤ manuscriptRank from le_rfl)
  refine ⟨_,operator_gap_pos δ hδ,?_⟩
  intro p
  let eq := Fintype.equivFin BinaryPairedPrefix.States
  let es := Fintype.equivFin BinaryUniversalPrefix.Tape
  let zₚ := z eq es p
  let C := NativeQuadraticEndToEndEvidence.evidence eq es p
  let W := toWitness C δ hSep
  refine operator_of_witness hδ W ?_
  intro _ hp
  exact raw_negative_all C.law (wire zₚ) C.joinWire (rels zₚ) (marker zₚ)
    (weights zₚ) δ hSep C.marker C.expected
    (fun h => hp ((halts_iff_periodic eq es p).mpr h))

open NativeOrderedEmitter

/-- The literal sorted row array, including repetitions, is produced by
a deterministic polynomial-time emitter on raw machine inputs. -/
theorem quadratic_operators_polytime :
    ∃ emit : RawInput → Table,
      ComputableInPolyTime emit encRaw tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ p,
        OperatorPromise (baseArray (emit p)) gap (halts p) := by
  obtain ⟨gap,hgap,h⟩ := quadratic_operator_correct
  refine ⟨sortTable ∘ unamplifiedCompiler,
    sortTable_polytime.comp unamplifiedCompiler_polytime,gap,hgap,?_⟩
  intro p
  simpa only [Function.comp_apply,baseArray_sortTable] using h p

open Turing.MultiTapeTM.Universal (Desc)
open NativeExplicitTableHalting (rawTable rawTable_halts rawTable_polytime)
open NativeTableSerializationPrimrec (eDesc)

/-- The exact same revised emitter on the explicit deterministic
transition-table encoding with binary input. -/
theorem quadratic_operators_explicit_tables :
    ∃ emit : Desc × List Bool → Table,
      ComputableInPolyTime emit (encPair eDesc encBits) tableEncoding ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ p,
        OperatorPromise (baseArray (emit p)) gap ((p.1.eval (p.2.map Bool.toNat)).Dom) := by
  obtain ⟨f,hf,gap,hgap,h⟩ := quadratic_operators_polytime
  refine ⟨f ∘ rawTable,hf.comp rawTable_polytime,gap,hgap,?_⟩
  intro p
  simpa only [Function.comp_apply,rawTable_halts] using h (rawTable p)

end
end HaltingLCS.NativeRevisionOperator

#print axioms HaltingLCS.NativeRevisionOperator.operator_of_witness
#print axioms HaltingLCS.NativeRevisionOperator.quadratic_operator_correct
#print axioms HaltingLCS.NativeRevisionOperator.quadratic_operators_polytime
#print axioms HaltingLCS.NativeRevisionOperator.quadratic_operators_explicit_tables
