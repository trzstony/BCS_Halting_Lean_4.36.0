module

public import VidickWirePromiseCompleteness
public import Papers.LowTotalDegree.BCSHalting.ALTFiniteReconstruction
import Mathlib.Tactic

/-! The exact rational three-variable wire promise is RE-complete.
The fixed finite universal machine uses the ambient rank reconstruction
produced by the checked finite-tuple theorem. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.VidickWirePromiseTheorem

open QuantumParallelRepetition
open RationalVerifierCode RationalComparisonRows VerifierWireFormat
open PrecisionVerifierEndpoint PrecisionUniformFromRankModel PrecisionCoordinateReconstruction
open UniversalFiniteTM0 (machine)
open UniversalTM0Pipeline (Program)
open UniversalComputableVerifierEndpoint
open VidickWirePromise VidickWirePromiseCompleteness
open TaggedRawVerifierWeights (EncodedRow)
open HaltingGameValue (GameData)

theorem pinned_ambient_reconstruction :
    AmbientReconstruction pinnedRank (EJPrecisionBounds.bounds pinnedRank) machine :=
  ambient_of_coordinate_reconstruction ALTFiniteReconstruction.coordinate_reconstruction

/-- The concrete numeric promise has a recursively enumerable separator,
and every recursively enumerable predicate has a total computable
many-one reduction to the promise. The completeness side is attained
by a finite-dimensional strategy. -/
theorem wire_promise_re_complete :
    REPred accepts ∧
      (∀ (L : List EncodedRow) (h : ValidWire L),
        let G := ThreeVariableVerifierCore.game (sampler (canonical L h))
        (VidickPerfectTransport.Perfect G → accepts L) ∧ (entangledValue G ≤ 914 / 1000 → ¬ accepts L)) ∧
      ∀ {α : Type} [Primcodable α] {p : α → Prop}, REPred p → WireReduction p := by
  obtain ⟨hAccepts, hReduce⟩ := promise_complete_of_reconstruction pinned_ambient_reconstruction
  refine ⟨hAccepts, ?_, fun hp => hReduce hp⟩
  intro L h
  exact ⟨fun ⟨S, hS⟩ => accepts_perfect L h S hS, rejects_no_case L h⟩

open ExecutableFieldTables

/-- The literal universal-program input reduces to valid ordered
positive wire rows, with attained perfection versus value at most .914. -/
theorem halt_wire_reduction :
    WireReduction (fun p : Program => (p.eval 0).Dom) := by
  obtain ⟨e, P, hp⟩ := exists_pinned_universal_output_of_reconstruction pinned_ambient_reconstruction
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, _, k, hk, H⟩ := hp
  exact halt_reduction labelEquiv T pinnedRank k hk C hC H

/-- The same executable GameData has the exact gap and strict
semidecision equivalence with halting. -/
theorem universal_game_gap_semidecider :
    ∃ G : Program → GameData, Computable G ∧
      REPred (fun p => (19 : ℝ) / 20 < MIPRE.quantumValue (G p).game) ∧
      ∀ p : Program,
        ((p.eval 0).Dom → MIPRE.quantumValue (G p).game = 1) ∧
        (¬ (p.eval 0).Dom → MIPRE.quantumValue (G p).game ≤ 914 / 1000) ∧
        ((19 : ℝ) / 20 < MIPRE.quantumValue (G p).game ↔ (p.eval 0).Dom) := by
  obtain ⟨e, P, hp⟩ := exists_pinned_universal_output_of_reconstruction pinned_ambient_reconstruction
  let := labelField P.tables e P.valid
  let := charTwo P.tables e P.valid
  let := algebra P.tables e P.valid
  let T : TraceTable (Label 8192) := ⟨fun z => P.trace.get z.val, P.trace_correct⟩
  obtain ⟨C, hC, _, k, hk, H⟩ := hp
  obtain ⟨G, hG, hCases⟩ := VidickUniversalEndpoint.exact_description labelEquiv T pinnedRank k hk C hC H
  refine ⟨G, hG, VidickTaggedData.semidecides_of_exact_description G hG _ (fun _ => rfl), ?_⟩
  intro p
  obtain ⟨hy, hn⟩ := hCases p
  refine ⟨hy, hn, ?_⟩
  constructor
  · intro hp
    by_contra h
    linarith only [hp, hn h]
  · intro hp
    rw [hy hp]
    norm_num

end Papers.LowTotalDegree.BCSHalting.VidickWirePromiseTheorem
