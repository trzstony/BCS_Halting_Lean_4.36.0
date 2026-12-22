import NativeBoundedStrategyPadding
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSSpecification
open QuantumParallelRepetition NativeBoundedStrategyPadding

/-- Feasibility on two public coordinate spaces. The state may be mixed and
the effects need only be a POVM, as in the original game. -/
def FixedStrategy {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (D : ℕ) (R : DensityMatrix (Fin D × Fin D))
    (P : X → POVM A (Fin D)) (Q : Y → POVM B (Fin D)) : Strategy G :=
  { Alice := Fin D, Bob := Fin D, state := R, aliceMeasurement := P, bobMeasurement := Q }


theorem fixedStrategy_of_bounds {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} (T : Strategy G) (D : ℕ)
    (hA : Fintype.card T.Alice ≤ D) (hB : Fintype.card T.Bob ≤ D) (a₀ : A) (b₀ : B) :
    ∃ (R : DensityMatrix (Fin D × Fin D)) (P : X → POVM A (Fin D))
      (Q : Y → POVM B (Fin D)),
      (FixedStrategy G D R P Q).winProbability = T.winProbability := by
  let S := finPad T D hA hB a₀ b₀
  refine ⟨S.state, S.aliceMeasurement, S.bobMeasurement, ?_⟩
  change S.winProbability = T.winProbability
  exact finPad_win T D hA hB a₀ b₀

end HaltingLCS.NativeHaltingLCSSpecification
#print axioms HaltingLCS.NativeHaltingLCSSpecification.fixedStrategy_of_bounds
