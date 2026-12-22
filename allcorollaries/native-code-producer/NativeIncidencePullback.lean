import Papers.LowTotalDegree.BCSHalting.SampledComparisonGame

set_option autoImplicit false
namespace HaltingLCS.IncidencePullback
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition SampledComparisonGame
open scoped BigOperators

noncomputable section
variable {I X Y X' Y' A B : Type}
variable [Fintype I] [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype A] [Fintype B]

def pull (G : Game X Y A B) {H : Game X' Y' A B} (S : Strategy H)
    (f : X → X') (g : Y → Y') : Strategy G where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := S.aliceMeasurement (f x)
  bobMeasurement y := S.bobMeasurement (g y)

/-- Same weighted hidden incidences and acceptance checks give equal scores
after pulling a strategy back along deterministic question maps. -/
theorem pull_score (G : Game X Y A B) (H : Game X' Y' A B) (S : Strategy H)
    (f : X → X') (g : Y → Y') (p : I → ℝ) (qx : I → X) (qy : I → Y)
    (hG : G.questionWeight = pushedWeight p qx qy)
    (hH : H.questionWeight = pushedWeight p (f ∘ qx) (g ∘ qy))
    (hpred : ∀ i a b, G.predicate (qx i) (qy i) a b =
      H.predicate (f (qx i)) (g (qy i)) a b) :
    (pull G S f g).winProbability = S.winProbability := by
  unfold Strategy.winProbability
  rw [hG,hH,sum_pushedWeight,sum_pushedWeight]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, hpred]
  rfl

theorem value_le (G : Game X Y A B) (H : Game X' Y' A B)
    (f : X → X') (g : Y → Y') (p : I → ℝ) (qx : I → X) (qy : I → Y)
    (hG : G.questionWeight = pushedWeight p qx qy)
    (hH : H.questionWeight = pushedWeight p (f ∘ qx) (g ∘ qy))
    (hpred : ∀ i a b, G.predicate (qx i) (qy i) a b =
      H.predicate (f (qx i)) (g (qy i)) a b) :
    entangledValue H ≤ entangledValue G := by
  by_cases hs : (Set.range (Strategy.winProbability (G := H))).Nonempty
  · change sSup _ ≤ entangledValue G
    refine csSup_le hs ?_
    rintro _ ⟨S,rfl⟩
    rw [← pull_score G H S f g p qx qy hG hH hpred]
    exact le_csSup (winProbabilities_bddAbove G) ⟨_,rfl⟩
  · unfold entangledValue at ⊢
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
    exact entangledValue_nonneg G

end
end HaltingLCS.IncidencePullback

#print axioms HaltingLCS.IncidencePullback.value_le
