import NativeGridStrategyBridge

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open QuantumParallelRepetition
variable {d : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A]
  [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

theorem strategy_has_zero (G : Game X Y A B) (S : Strategy G)
    (E : Enums X Y A B S.Alice S.Bob)
    (e : (FactorKey X Y A B S.Alice S.Bob × Bool) ≃ Fin d)
    (w : X → Y → ℚ) (hw : ∀ x y, (w x y : ℝ) = G.questionWeight x y)
    (a : ℚ) (hscore : (a : ℝ) ≤ S.winProbability) :
    ∃ z ∈ cube d, (residual E (symbolic e) w G.predicate a).real z = 0 := by
  classical
  obtain ⟨KR, hR, hRb⟩ := density_gram_bounded S.state.matrix S.state.positive S.state.trace_one
  have hA x b := povm_gram_bounded (S.aliceMeasurement x).effect
    (S.aliceMeasurement x).positive (S.aliceMeasurement x).complete b
  choose KA hKA hKAb using hA
  have hB y b := povm_gram_bounded (S.bobMeasurement y).effect
    (S.bobMeasurement y).positive (S.bobMeasurement y).complete b
  choose KB hKB hKBb using hB
  let v : FactorKey X Y A B S.Alice S.Bob → ℂ := fun k =>
    match k with
    | .inl (i,j) => KR i j
    | .inr (.inl (x,b,i,j)) => KA x b i j
    | .inr (.inr (y,b,i,j)) => KB y b i j
  let z := packedPoint e v
  have hv : ∀ k, |(v k).re| ≤ 1 ∧ |(v k).im| ≤ 1 := by
    rintro (⟨i,j⟩ | (⟨x,b,i,j⟩ | ⟨y,b,i,j⟩))
    · exact hRb i j
    · exact hKAb x b i j
    · exact hKBb y b i j
  have hR' : MatrixExpr.eval (stateEffect E (symbolic e)) z = S.state.matrix := by
    rw [stateEffect, MatrixExpr.eval_gram E.joint.list E.joint.nodup E.joint.all_mem,
      eval_symbolic_state]
    exact hR.symm
  have hA' (x : X) (b : A) :
      MatrixExpr.eval (aliceEffect E (symbolic e) x b) z = (S.aliceMeasurement x).effect b := by
    rw [aliceEffect, MatrixExpr.eval_gram E.alice.list E.alice.nodup E.alice.all_mem,
      eval_symbolic_alice]
    exact (hKA x b).symm
  have hB' (y : Y) (b : B) :
      MatrixExpr.eval (bobEffect E (symbolic e) y b) z = (S.bobMeasurement y).effect b := by
    rw [bobEffect, MatrixExpr.eval_gram E.bob.list E.bob.nodup E.bob.all_mem,
      eval_symbolic_bob]
    exact (hKB y b).symm
  refine ⟨z,packedPoint_mem e v hv, (residual_zero_iff E (symbolic e) w G.predicate a z).mpr ?_⟩
  refine ⟨by simpa [hR'] using S.state.trace_one, ?_, ?_, ?_⟩
  · intro x
    simp [hA', (S.aliceMeasurement x).complete]
  · intro y
    simp [hB', (S.bobMeasurement y).complete]
  · rw [score_eval]
    simp only [hR', hA', hB', hw]
    exact hscore

end HaltingLCS.NativeGridFeasibility.GridGame.FixedGame
#print axioms HaltingLCS.NativeGridFeasibility.GridGame.FixedGame.strategy_has_zero
