module

public import Papers.LowTotalDegree.BCSHalting.RecoveryMainTex
import Mathlib.Tactic

/-! The manuscript's final averaging over a finite shared seed preserves
the original conditional states and spaces, one seed at a time. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryFiniteSeed

open Finset RecoveryIntegration
open scoped BigOperators

variable {F X Y Seed : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] [Fintype Seed] {k b : ℕ}

/-- A finite shared seed is unchanged by recovery and can use the same
original probability weights. -/
theorem projective_recovery (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (hq : 6400 ≤ Fintype.card F)
    (p : Seed → ℝ) (hp : ∀ s, 0 ≤ p s)
    (S : Seed → QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk)) :
    ∃ T : Seed → QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      (∀ s, (T s).Alice = (S s).Alice ∧ (T s).Bob = (S s).Bob ∧
        HEq (T s).state (S s).state ∧ GameDilation.IsProjective (T s)) ∧
      (∑ s, p s * (1 - (T s).winProbability)) ≤
        52000 * constant * (∑ s, p s * (1 - (S s).winProbability)) := by
  choose T hT using fun s => RecoveryMainTex.projective_recovery D hb hk hq (S s)
  refine ⟨T, fun s => ⟨(hT s).1, (hT s).2.1, (hT s).2.2.1, (hT s).2.2.2.1⟩, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hT s).2.2.2.2 (hp s)

end Papers.LowTotalDegree.BCSHalting.RecoveryFiniteSeed
