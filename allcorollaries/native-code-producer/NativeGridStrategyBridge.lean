import NativeGridFactorVariables
import NativeGridGramBounds
import Papers.LowTotalDegree.BCSHalting.UpstreamGame

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open QuantumParallelRepetition
variable {d : ℕ} {X Y A B P Q : Type} [Fintype X] [Fintype Y] [Fintype A]
  [Fintype B] [Fintype P] [Fintype Q] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq P] [DecidableEq Q]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem outcome_eval (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (z : Fin d → ℝ) (x : X) (y : Y) (a : A) (b : B) :
    (outcome E F x y a b).real z =
      (Matrix.trace (MatrixExpr.eval (stateEffect E F) z *
        (MatrixExpr.eval (aliceEffect E F x a) z ⊗ₖ
          MatrixExpr.eval (bobEffect E F y b) z))).re := by
  change (CExpr.eval _ z).re = _
  rw [MatrixExpr.eval_trace E.joint.list E.joint.nodup E.joint.all_mem,
    MatrixExpr.eval_multiply E.joint.list E.joint.nodup E.joint.all_mem,
    MatrixExpr.eval_kron]

theorem score_eval (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (z : Fin d → ℝ) (w : X → Y → ℚ) (payoff : X → Y → A → B → Bool) :
    (score E F w payoff).real z =
      ∑ x : X, ∑ y : Y, (w x y : ℝ) * ∑ a : A, ∑ b : B,
        if payoff x y a b = true then
          (Matrix.trace (MatrixExpr.eval (stateEffect E F) z *
          (MatrixExpr.eval (aliceEffect E F x a) z ⊗ₖ
            MatrixExpr.eval (bobEffect E F y b) z))).re else 0 := by
  unfold score
  rw [sumExpr_real_fintype _ E.questionsA.nodup E.questionsA.all_mem]
  apply Finset.sum_congr rfl; intro x _
  rw [sumExpr_real_fintype _ E.questionsB.nodup E.questionsB.all_mem]
  apply Finset.sum_congr rfl; intro y _
  simp only [Expr.real]
  congr 1
  rw [sumExpr_real_fintype _ E.answersA.nodup E.answersA.all_mem]
  apply Finset.sum_congr rfl; intro a _
  rw [sumExpr_real_fintype _ E.answersB.nodup E.answersB.all_mem]
  apply Finset.sum_congr rfl; intro b _
  split <;> simp_all [outcome_eval, Expr.real]

theorem MatPSD {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Enumeration ι) (K : MatrixExpr.Mat d ι ι) (z : Fin d → ℝ) :
    (MatrixExpr.eval (MatrixExpr.gram E.list K) z).PosSemidef := by
  rw [MatrixExpr.eval_gram E.list E.nodup E.all_mem]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The zero residual directly constructs the same-dimension strategy in
the project's original finite-dimensional game model. -/
noncomputable def strategy_of_zero
    (G : Game X Y A B) (E : Enums X Y A B P Q) (F : Factors d X Y A B P Q)
    (w : X → Y → ℚ) (a : ℚ) (z : Fin d → ℝ)
    (hz : (residual E F w G.predicate a).real z = 0) : Strategy G := by
  let h := (residual_zero_iff E F w G.predicate a z).mp hz
  exact {
    Alice := P
    Bob := Q
    state := ⟨MatrixExpr.eval (stateEffect E F) z, MatPSD E.joint F.state z, h.1⟩
    aliceMeasurement := fun x =>
      ⟨fun b => MatrixExpr.eval (aliceEffect E F x b) z, fun b => MatPSD E.alice (F.alice x b) z, h.2.1 x⟩
    bobMeasurement := fun y =>
      ⟨fun b => MatrixExpr.eval (bobEffect E F y b) z, fun b => MatPSD E.bob (F.bob y b) z, h.2.2.1 y⟩ }

theorem strategy_of_zero_score (G : Game X Y A B) (E : Enums X Y A B P Q)
    (F : Factors d X Y A B P Q) (w : X → Y → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = G.questionWeight x y)
    (a : ℚ) (z : Fin d → ℝ)
    (hz : (residual E F w G.predicate a).real z = 0) :
    (a : ℝ) ≤ (strategy_of_zero G E F w a z hz).winProbability := by
  have h := ((residual_zero_iff E F w G.predicate a z).mp hz).2.2.2
  rw [score_eval] at h
  simp only [hw] at h
  exact h

end HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

#print axioms HaltingLCS.NativeGridFeasibility.GridGame.FixedGame.strategy_of_zero_score
