import NativeGridLiteralNumericGame
import GameEquivTransport
import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition SampledComparisonGame
noncomputable section
variable (L : List Row) (hL : 0 < L.length)

def legalAnswer (i : Fin L.length) (a : Bool × Bool) : Answer :=
  (decodeThreeAnswer (L.get i).2.2.2 a).val

def legalGame : Game (Fin L.length) (Fin (bound L)) (Bool × Bool) Bool where
  questionWeight := (rawGame L hL).questionWeight
  weight_nonneg := (rawGame L hL).weight_nonneg
  weight_normalized := (rawGame L hL).weight_normalized
  predicate i v a b := (rawGame L hL).predicate i v (legalAnswer L i a) b

private theorem repair_keeps_accept (i : Fin L.length) (v : Fin (bound L)) (a : Answer) (b : Bool)
    (ha : (rawGame L hL).predicate i v a b = true) :
    (legalGame L hL).predicate i v (a.1,a.2.1) b = true := by
  have hp : parity3 a = (L.get i).2.2.2 := (of_decide_eq_true ha).1
  change (rawGame L hL).predicate i v (repairThreeAnswer (L.get i).2.2.2 a) b = true
  rwa [repairThreeAnswer_eq_of_legal hp]

theorem raw_legal_value_eq : entangledValue (rawGame L hL) = entangledValue (legalGame L hL) := by
  refine le_antisymm ?_ ?_
  · exact OutcomeLegalize.value_le (fun _ (a : Answer) => (a.1,a.2.1)) (fun _ => id) rfl
      (fun i v a b _ => repair_keeps_accept L hL i v a b)
  · exact OutcomeLegalize.value_le (legalAnswer L) (fun _ => id) rfl (fun _ _ _ _ _ h => h)

theorem numeric_legal_value_eq :
    entangledValue (numericGame L hL) = entangledValue (legalGame L hL) := by
  trans entangledValue (rawGame L hL)
  · exact HaltingLCS.GameEquivTransport.value_eq _ _ (Equiv.refl _) (Equiv.refl _)
      answerEquiv boolEquiv (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  · exact raw_legal_value_eq L hL

theorem numeric_perfect_iff_legal :
    (∃ T : Strategy (numericGame L hL), T.winProbability = 1) ↔
      ∃ T : Strategy (legalGame L hL), T.winProbability = 1 := by
  have hraw : (∃ T : Strategy (numericGame L hL), T.winProbability = 1) ↔
      ∃ T : Strategy (rawGame L hL), T.winProbability = 1 := by
    constructor
    · rintro ⟨T,hT⟩
      refine ⟨HaltingLCS.GameEquivTransport.pull _ T (Equiv.refl _) (Equiv.refl _)
        answerEquiv.symm boolEquiv.symm,?_⟩
      refine (HaltingLCS.GameEquivTransport.pull_score (Equiv.refl _) (Equiv.refl _)
        answerEquiv.symm boolEquiv.symm (fun _ _ => rfl) ?_ T).trans hT
      intro i v a b
      change (rawGame L hL).predicate i v (answerEquiv (answerEquiv.symm a))
        (boolEquiv (boolEquiv.symm b)) = _
      simp
    · rintro ⟨T,hT⟩
      refine ⟨HaltingLCS.GameEquivTransport.pull _ T (Equiv.refl _) (Equiv.refl _)
        answerEquiv boolEquiv,?_⟩
      exact (HaltingLCS.GameEquivTransport.pull_score (Equiv.refl _) (Equiv.refl _)
        answerEquiv boolEquiv (fun _ _ => rfl) (fun _ _ _ _ => rfl) T).trans hT
  rw [hraw]
  constructor
  · rintro ⟨S,hS⟩
    let T := OutcomeLegalize.pushBoth (H := legalGame L hL) S
      (fun _ a => (a.1,a.2.1)) (fun _ => id)
    have hv : S.winProbability ≤ T.winProbability :=
      OutcomeLegalize.pushBoth_win_le S _ _ rfl (fun i v a b _ => repair_keeps_accept L hL i v a b)
    exact ⟨T,le_antisymm T.winProbability_le_one (hS ▸ hv)⟩
  · rintro ⟨S,hS⟩
    let T := OutcomeLegalize.pushBoth (H := rawGame L hL) S (legalAnswer L) (fun _ => id)
    have hv : S.winProbability ≤ T.winProbability :=
      OutcomeLegalize.pushBoth_win_le S _ _ rfl (fun _ _ _ _ _ hh => hh)
    exact ⟨T,le_antisymm T.winProbability_le_one (hS ▸ hv)⟩

end
end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.numeric_legal_value_eq
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.numeric_perfect_iff_legal
