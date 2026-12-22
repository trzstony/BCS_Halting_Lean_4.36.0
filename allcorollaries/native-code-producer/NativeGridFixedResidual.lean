import NativeGridStrategyRealization

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HaltingLCS.NativeGridFeasibility.GridGame.FixedGame

open QuantumParallelRepetition

variable {d D : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

def fixedAt (G : Game X Y A B) (D : ℕ)
    (R : DensityMatrix (Fin D × Fin D)) (P : X → POVM A (Fin D))
    (Q : Y → POVM B (Fin D)) : Strategy G :=
  { Alice := Fin D, Bob := Fin D, state := R, aliceMeasurement := P, bobMeasurement := Q }

theorem fixed_iff_residual (G : Game X Y A B)
    (E : Enums X Y A B (Fin D) (Fin D))
    (e : (FactorKey X Y A B (Fin D) (Fin D) × Bool) ≃ Fin d)
    (w : X → Y → ℚ) (hw : ∀ x y, (w x y : ℝ) = G.questionWeight x y)
    (a : ℚ) :
    (∃ (R : DensityMatrix (Fin D × Fin D)) (P : X → POVM A (Fin D))
      (Q : Y → POVM B (Fin D)), (a : ℝ) ≤ (fixedAt G D R P Q).winProbability) ↔
      ∃ z ∈ cube d, (residual E (symbolic e) w G.predicate a).real z = 0 := by
  constructor
  · rintro ⟨R,P,Q,h⟩
    exact strategy_has_zero G (fixedAt G D R P Q) E e w hw a h
  · rintro ⟨z,_,hz⟩
    let S := strategy_of_zero G E (symbolic e) w a z hz
    have hs := strategy_of_zero_score G E (symbolic e) w hw a z hz
    exact ⟨S.state, S.aliceMeasurement, S.bobMeasurement, hs⟩

end HaltingLCS.NativeGridFeasibility.GridGame.FixedGame
#print axioms HaltingLCS.NativeGridFeasibility.GridGame.FixedGame.fixed_iff_residual
