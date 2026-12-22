import SupportedQuestionTransport
import Papers.LowTotalDegree.BCSHalting.TaggedVerifierValue

/-! Padded model of a rectangular game. Names accessible to one player
are tagged injectively; artificial questions have zero probability and
artificial answers never win. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairPadding
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open scoped BigOperators
noncomputable section

variable {X Y A B X' Y' A' B' : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
variable (G : Game X Y A B) (ex : X ↪ X') (ey : Y ↪ Y') (ea : A ↪ A') (eb : B ↪ B')

def weight (x : X') (y : Y') : ℝ := by
  classical
  exact if x ∈ Set.range ex ∧ y ∈ Set.range ey then
    G.questionWeight (Function.invFun ex x) (Function.invFun ey y) else 0

theorem weight_image (x : X) (y : Y) :
    weight G ex ey (ex x) (ey y) = G.questionWeight x y := by
  classical
  simp [weight, Function.leftInverse_invFun ex.injective _, Function.leftInverse_invFun ey.injective _]

theorem weight_outside (x : X') (y : Y') (h : x ∉ Set.range ex ∨ y ∉ Set.range ey) :
    weight G ex ey x y = 0 := by
  classical
  unfold weight
  split
  · rename_i h'
    rcases h with h | h
    · exact False.elim (h h'.1)
    · exact False.elim (h h'.2)
  · rfl

def expanded : Game X' Y' A B where
  questionWeight := weight G ex ey
  weight_nonneg x y := by
    classical
    unfold weight
    split
    · apply G.weight_nonneg
    · exact le_rfl
  weight_normalized := by
    rw [SupportedQuestionTransport.sum_supported ex _ (fun x hx => by
      apply Finset.sum_eq_zero
      intro y _
      exact weight_outside G ex ey x y (Or.inl hx))]
    simp_rw [SupportedQuestionTransport.sum_supported ey _ (fun y hy =>
      weight_outside G ex ey (ex _) y (Or.inr hy)),weight_image]
    exact G.weight_normalized
  predicate x y a b := G.predicate (Function.invFun ex x) (Function.invFun ey y) a b

def padded : Game X' Y' A' B' where
  questionWeight := weight G ex ey
  weight_nonneg := (expanded G ex ey).weight_nonneg
  weight_normalized := (expanded G ex ey).weight_normalized
  predicate x y a b := by
    classical
    exact if a ∈ Set.range ea ∧ b ∈ Set.range eb then
      (expanded G ex ey).predicate x y (Function.invFun ea a) (Function.invFun eb b)
      else false

theorem padded_image (x : X') (y : Y') (a : A) (b : B) :
    (padded G ex ey ea eb).predicate x y (ea a) (eb b) =
      (expanded G ex ey).predicate x y a b := by
  classical
  simp [padded, Function.leftInverse_invFun ea.injective _, Function.leftInverse_invFun eb.injective _]

theorem padded_accept (x : X') (y : Y') (a : A') (b : B')
    (h : (padded G ex ey ea eb).predicate x y a b = true) :
    a ∈ Set.range ea ∧ b ∈ Set.range eb := by
  classical
  by_contra hn
  simp [padded] at h
  exact hn h.1

theorem expanded_image (x : X) (y : Y) (a : A) (b : B) :
    (expanded G ex ey).predicate (ex x) (ey y) a b = G.predicate x y a b := by
  classical
  simp [expanded, Function.leftInverse_invFun ex.injective _, Function.leftInverse_invFun ey.injective _]

theorem value_padded : entangledValue (padded G ex ey ea eb) = entangledValue G :=
  (TaggedVerifierValue.padded_value (expanded G ex ey) (padded G ex ey ea eb) ea eb rfl
    (padded_image G ex ey ea eb) (padded_accept G ex ey ea eb)).trans
  (SupportedQuestionTransport.value_eq_of_zero_extension (expanded G ex ey) G ex ey
    (weight_image G ex ey) (expanded_image G ex ey) (weight_outside G ex ey))

theorem perfect_padded (S : Strategy G) (hS : S.winProbability = 1) :
    ∃ T : Strategy (padded G ex ey ea eb), T.winProbability = 1 := by
  classical
  let U : Strategy (expanded G ex ey) :=
    ⟨S.Alice,S.Bob,S.state,S.aliceMeasurement ∘ Function.invFun ex,
      S.bobMeasurement ∘ Function.invFun ey⟩
  let f (x : X') (y : Y') : ℝ := weight G ex ey x y *
    ∑ a, ∑ b, if (expanded G ex ey).predicate x y a b = true then
      U.outcomeProbability x y a b else 0
  have hWin : U.winProbability = S.winProbability := by
    change (∑ x, ∑ y, f x y) = _
    rw [SupportedQuestionTransport.sum_supported ex _ (fun x hx => by
      apply Finset.sum_eq_zero
      intro y _
      simp [f,weight_outside G ex ey x y (Or.inl hx)])]
    have hy (x : X) (y : Y') (hn : y ∉ Set.range ey) : f (ex x) y = 0 := by
      simp [f,weight_outside G ex ey (ex x) y (Or.inr hn)]
    simp_rw [SupportedQuestionTransport.sum_supported ey _ (hy _)]
    have hP (x : X) (y : Y) (a : A) (b : B) :
        U.outcomeProbability (ex x) (ey y) a b = S.outcomeProbability x y a b := by
      unfold Strategy.outcomeProbability Strategy.jointEffect
      simp [U,Function.leftInverse_invFun ex.injective _,Function.leftInverse_invFun ey.injective _]
    simp only [f,weight_image,expanded_image,hP,Strategy.winProbability]
  let T : Strategy (padded G ex ey ea eb) :=
    OutcomeLegalize.pushBoth U (fun _ => ea) (fun _ => eb)
  have hT : U.winProbability ≤ T.winProbability :=
    OutcomeLegalize.pushBoth_win_le U (fun _ => ea) (fun _ => eb) rfl
      (fun x y a b _ h => (padded_image G ex ey ea eb x y a b).trans h)
  rw [hWin,hS] at hT
  exact ⟨T,le_antisymm T.winProbability_le_one hT⟩

end
end HaltingLCS.NativeMIPFairPadding

#print axioms HaltingLCS.NativeMIPFairPadding.value_padded

#print axioms HaltingLCS.NativeMIPFairPadding.perfect_padded
