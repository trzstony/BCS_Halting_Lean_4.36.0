import NativeStrategyAtDimension
import NativeSharedStateBoundReduction

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeHaltingLCSSpecification
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open NativeRowSyntax (FinalWord)
open NativeBoundedStrategyPadding

def FixedBoundedSuccess (rows : List FinalWord) (D : ℕ) (a : ℝ) : Prop :=
  ∃ N : Nonempty (Fin (Decoded rows).length), let _ := N
    ∃ (R : DensityMatrix (Fin D × Fin D))
      (P : Fin (Decoded rows).length → POVM SampledComparisonGame.Answer (Fin D))
      (Q : NativeFinalListGame.Variable (Decoded rows) → POVM Bool (Fin D)),
      a ≤ (FixedStrategy (NativeFinalListGame.game (Decoded rows)) D R P Q).winProbability

theorem boundedSuccess_iff_fixed (rows : List FinalWord) (D : ℕ) (a : ℝ) :
    BoundedSuccess rows D a ↔ FixedBoundedSuccess rows D a := by
  constructor
  · rintro ⟨N, T, hA, hB, hw⟩
    obtain ⟨R, P, Q, he⟩ := fixedStrategy_of_bounds T D hA hB (false,false,false) false
    exact ⟨N, R, P, Q, he.symm ▸ hw⟩
  · rintro ⟨N, R, P, Q, hw⟩
    have hc : Fintype.card (Fin D) ≤ D := (Fintype.card_fin D).le
    exact ⟨N, FixedStrategy _ D R P Q, hc, hc, hw⟩

theorem not_boundedSuccess_zero (rows : List FinalWord) (a : ℝ) :
    ¬ BoundedSuccess rows 0 a := by
  rw [boundedSuccess_iff_fixed]
  rintro ⟨_, R, _, _, _⟩
  simpa [Matrix.trace] using R.trace_one

end HaltingLCS.NativeHaltingLCSSpecification

#print axioms HaltingLCS.NativeHaltingLCSSpecification.boundedSuccess_iff_fixed
#print axioms HaltingLCS.NativeHaltingLCSSpecification.not_boundedSuccess_zero
