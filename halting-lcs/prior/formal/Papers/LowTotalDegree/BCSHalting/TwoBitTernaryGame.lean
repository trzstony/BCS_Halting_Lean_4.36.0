module

public import Papers.LowTotalDegree.BCSHalting.ThreeVariableVerifierCore
public import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize
import Mathlib.Tactic

/-! Two-bit Alice answers for the actual ternary verifier. Compression
does not change the public questions, local spaces, or mixed state. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.TwoBitTernaryGame

open Finset Matrix QuantumParallelRepetition ThreeVariableVerifierCore
open SampledComparisonGame (Answer)
open OutcomeRelabel
open scoped Kronecker

abbrev Bits := Bool × Bool

theorem card_bits : Fintype.card Bits = 4 := by decide

variable {V : Type} [Fintype V]

omit [Fintype V] in
def expandAnswer (e : Equation V) (a : Bits) : Answer := (decodeThreeAnswer e.2 a).val

omit [Fintype V] in
def packAnswer (e : Equation V) (a : Answer) : Bits :=
  encodeThreeAnswer e.2 ⟨repairThreeAnswer e.2 a, repairThreeAnswer_legal e.2 a⟩

omit [Fintype V] in
theorem expand_pack (e : Equation V) (a : Answer) :
    expandAnswer e (packAnswer e a) = repairThreeAnswer e.2 a := by
  exact congrArg Subtype.val (decode_encodeThreeAnswer e.2
    (⟨repairThreeAnswer e.2 a, repairThreeAnswer_legal e.2 a⟩ : LegalThreeAnswer e.2))

omit [Fintype V] in
theorem pack_expand (e : Equation V) (a : Bits) : packAnswer e (expandAnswer e a) = a := by
  have ha : parity3 (expandAnswer e a) = e.2 := (decodeThreeAnswer e.2 a).property
  unfold packAnswer
  let z : LegalThreeAnswer e.2 := ⟨repairThreeAnswer e.2 (expandAnswer e a),
    repairThreeAnswer_legal e.2 _⟩
  have hz : z = decodeThreeAnswer e.2 a :=
    Subtype.ext (repairThreeAnswer_eq_of_legal ha)
  change encodeThreeAnswer e.2 z = a
  rw [hz, encode_decodeThreeAnswer]

/-- The verifier reconstructs the third bit using the visible row parity.
All question weights, including zero-mass pairs, are exactly unchanged. -/
def game (G : Game (Equation V) V Answer Bool) : Game (Equation V) V Bits Bool where
  questionWeight := G.questionWeight
  weight_nonneg := G.weight_nonneg
  weight_normalized := G.weight_normalized
  predicate e v a b := G.predicate e v (expandAnswer e a) b

variable {G : Game (Equation V) V Answer Bool}

noncomputable def compress (S : Strategy G) : Strategy (game G) := pushAlice S packAnswer
noncomputable def expand (T : Strategy (game G)) : Strategy G := pushAlice T expandAnswer

theorem expand_win (T : Strategy (game G)) :
    (expand T).winProbability = T.winProbability :=
  pushAlice_win T expandAnswer rfl (fun _ _ _ _ => rfl)

theorem compress_win_ge (hG : G.predicate = accept) (S : Strategy G) :
    S.winProbability ≤ (compress S).winProbability := by
  classical
  apply OutcomeLegalize.pushAlice_win_le S packAnswer rfl
  intro e v a b _ hacc
  have hpar : parity3 a = e.2 := by
    rw [hG, accept] at hacc
    exact (of_decide_eq_true hacc).1
  change G.predicate e v (expandAnswer e (packAnswer e a)) b = true
  rwa [expand_pack, repairThreeAnswer_eq_of_legal hpar]

private theorem outcome_zero_of_effect_zero (S : Strategy G) (e : Equation V) (v : V)
    (a : Answer) (b : Bool) (h : (S.aliceMeasurement e).effect a = 0) :
    S.outcomeProbability e v a b = 0 := by
  simp [Strategy.outcomeProbability, Strategy.jointEffect, h]

/-- Legalizing before packing is lossless on legal strategies: each
legal outcome has exactly the original Born probability in the typed game. -/
theorem compress_outcome_of_legal (S : Strategy G)
    (hS : ∀ e a, parity3 a ≠ e.2 → (S.aliceMeasurement e).effect a = 0)
    (e : Equation V) (v : V) (a : Bits) (b : Bool) :
    (compress S).outcomeProbability e v a b = S.outcomeProbability e v (expandAnswer e a) b := by
  classical
  let : ∀ z : Answer, Decidable (packAnswer e z = a) := Classical.decPred _
  rw [compress, pushAlice_outcome, sum_eq_single (expandAnswer e a)]
  · intro z hz hn
    apply outcome_zero_of_effect_zero S e v z b
    apply hS
    intro h
    have he := congrArg (expandAnswer e) (Finset.mem_filter.mp hz).2
    rw [expand_pack, repairThreeAnswer_eq_of_legal h] at he
    exact hn he
  · intro hn
    exact (hn (Finset.mem_filter.mpr ⟨mem_univ _, pack_expand e a⟩)).elim

/-- Every physical part of a strategy is unchanged by either answer map. -/
theorem strategy_space_state (S : Strategy G) (T : Strategy (game G)) :
    (compress S).Alice = S.Alice ∧ (compress S).Bob = S.Bob ∧ HEq (compress S).state S.state ∧
    (expand T).Alice = T.Alice ∧ (expand T).Bob = T.Bob ∧ HEq (expand T).state T.state :=
  ⟨rfl, rfl, HEq.rfl, rfl, rfl, HEq.rfl⟩

/-- Grouping existing projectors on the input spaces preserves projectivity. -/
theorem compress_projective (S : Strategy G) (hS : GameDilation.IsProjective S) :
    GameDilation.IsProjective (compress S) :=
  ⟨fun e => ProjectiveLegalRows.pushed_idempotent (S.aliceMeasurement e) (hS.1 e) (packAnswer e),
    hS.2⟩

/-- The typed game has exactly the unrestricted value of the original
game, and perfect finite-dimensional strategies transfer in both directions. -/
theorem same_value_and_attainment (hG : G.predicate = accept) :
    entangledValue G = entangledValue (game G) ∧
    ((∃ S : Strategy G, S.winProbability = 1) ↔
      ∃ T : Strategy (game G), T.winProbability = 1) := by
  classical
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · apply OutcomeLegalize.value_le packAnswer (fun _ => id) rfl
    intro e v a b _ hacc
    have hpar : parity3 a = e.2 := by
      rw [hG, accept] at hacc
      exact (of_decide_eq_true hacc).1
    change G.predicate e v (expandAnswer e (packAnswer e a)) b = true
    rwa [expand_pack, repairThreeAnswer_eq_of_legal hpar]
  · exact OutcomeLegalize.value_le expandAnswer (fun _ => id) rfl (fun _ _ _ _ _ h => h)
  · constructor
    · rintro ⟨S, hS⟩
      exact ⟨compress S, le_antisymm (compress S).winProbability_le_one (hS ▸ compress_win_ge hG S)⟩
    · rintro ⟨T, hT⟩
      exact ⟨expand T, (expand_win T).trans hT⟩

end Papers.LowTotalDegree.BCSHalting.TwoBitTernaryGame
