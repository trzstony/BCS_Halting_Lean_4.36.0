module

public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecovery
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRLine

/-! The checked fixed-line decoder supplies the two local witnesses for
the adjustable original-state guarantee on the actual verifier. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecoveryEndpoint

open QuantumParallelRepetition LocalVerifierSampler AdjustableVerifierSoundness
open AdjustableVerifierRecovery RecoveryIntegration

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

theorem projective_recovery (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (hq : 6400 ≤ Fintype.card F) (S : Strategy (verifier (F := F) D hb hk α hα hα₁)) :
    ∃ T : Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * constant * ratio (α : ℝ) * (1 - S.winProbability) := by
  let _ : DecidableEq (Fin 2) := RecoveryBLRLine.instDecidableEqFinOfNatNat_papers
  have hn : 2 < Fintype.card F ^ 2 :=
    (show 2 < (6400 : ℕ) ^ 2 by decide).trans_le (Nat.pow_le_pow_left hq 2)
  apply projective_recovery_of_lines D hb hk α hα hα₁ hq S
  · intro x l
    refine RecoveryBLRLine.line_decode D S l (leftAddress D x l.val)
      (leftAddress_injective D x l.val) ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hn
  · intro y l
    refine RecoveryBLRLine.line_decode D S l (rightAddress D y l.val)
      (rightAddress_injective D y l.val) ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hn

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecoveryEndpoint
