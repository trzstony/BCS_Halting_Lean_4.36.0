module

public import Papers.LowTotalDegree.BCSHalting.RecoveryMixedOutcome
public import Papers.LowTotalDegree.BCSHalting.RecoveryScore

/-! Repairing a local row before grouping cannot increase its tested mismatch. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer

open RecoveryPuncturedDesign RecoveryScore ThreeVariableVerifierCore
open QuantumParallelRepetition StrategyMatrix Finset

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype Y] {k : ℕ}
  (D : AffineGameReuse.Data X Y k)
  {G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D)
    SampledComparisonGame.Answer Bool}

open Classical in
theorem answerPOVM_loss_le [Fintype (RecoveryPuncturedDesign.Point (Fin 2) F → ZMod 2)]
    (S : Strategy G) (p : OrderedPair (Fin 2) F)
    (e : Equation (Variable (F := F) D)) (he : e.2 = false) (hi : Function.Injective e.1)
    (i : Fin 3) :
    MixedBlock.prob S.state.matrix (answerPOVM p (asLocalPOVM (S.aliceMeasurement e)))
      (mapOutcome bit (asLocalPOVM (S.bobMeasurement (e.1 i))))
      (fun f b => f (entry p i) ≠ b) ≤ reject D S e (e.1 i) := by
  unfold answerPOVM
  rw [mixed_prob_mapOutcome S.state.positive, prob_eq_sum, reject, prob_eq_sum]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases h : accept e (e.1 i) a b = true
  · have hh := (show
        parity3 a = e.2 ∧ responseAtSlot a i = b from by
          simpa only [accept_slot_eq e hi i, decide_eq_true_eq] using h)
    rw [he] at hh
    simp [h, word_at_entry, repairThreeAnswer_eq_of_legal hh.1, hh.2]
  · simp only [h, word_at_entry]
    split <;> first | exact le_rfl | exact S.outcomeProbability_nonneg _ _ _ _

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRAnswer
