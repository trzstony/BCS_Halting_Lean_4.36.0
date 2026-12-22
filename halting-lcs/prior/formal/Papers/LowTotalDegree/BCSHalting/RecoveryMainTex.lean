module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBranchAssembly
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRLine
import Mathlib.Tactic

/-! The original-state projective recovery theorem for the actual
reweighted three-variable verifier of Section 9. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryMainTex

open LocalVerifierSampler ThreeVariableVerifierCore RecoveryBranchAssembly RecoveryIntegration

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

/-- The actual verifier recovers one projective repeated-game strategy
on the same two local spaces and the same state, with rejection at most
52000 B times the original rejection. Here B is the explicit absolute
constant from the sharp punctured and one-bit affine decoders. -/
theorem projective_recovery (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (hq : 6400 ≤ Fintype.card F)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk)) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  let _ : DecidableEq (Fin 2) := RecoveryBLRLine.instDecidableEqFinOfNatNat_papers
  have hn : 2 < Fintype.card F ^ 2 :=
    (show 2 < (6400 : ℕ) ^ 2 by decide).trans_le (Nat.pow_le_pow_left hq 2)
  apply recover_from_fixed_lines D hb hk S hq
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

end Papers.LowTotalDegree.BCSHalting.RecoveryMainTex
