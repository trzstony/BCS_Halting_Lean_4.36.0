module

public import Papers.LowTotalDegree.BCSHalting.RecoveryMainTex
public import Papers.LowTotalDegree.BCSHalting.SerializedRevisedVerifier
import Mathlib.Tactic

/-! The same-state recovery theorem applies to the output serializer,
not only to its verifier before pointwise slope-name permutation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.SerializedProjectiveRecovery

open ThreeVariableVerifierCore QuantumParallelRepetition
open SampledComparisonGame (Answer)
open SerializedRevisedVerifier VerifierCodeRenaming VerifierSlopeRenaming

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b q : ℕ}

set_option synthInstance.maxSize 900 in
-- Both strategy types use the same finite dependent answer alphabets.
set_option maxHeartbeats 1600000 in
-- Transport only the question names, retaining the literal state matrix.
theorem projective_recovery (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (hq : 6400 ≤ Fintype.card F)
    (S : Strategy (game (rational e T D hb hk))) :
    ∃ R : Strategy (AffineGameReuse.asGame D hb),
      R.Alice = S.Alice ∧ R.Bob = S.Bob ∧ HEq R.state S.state ∧ GameDilation.IsProjective R ∧
      1 - R.winProbability ≤ 52000 * RecoveryIntegration.constant * (1 - S.winProbability) := by
  let S' := forward (varPerm e D) S
  have hS' (G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool)
      (hG : game (sampler (varPerm e D) (rational e T D hb hk)) = G) :
      ∃ W : Strategy G, W.Alice = S.Alice ∧ W.Bob = S.Bob ∧ HEq W.state S.state ∧
        W.winProbability = S.winProbability := by
    subst G
    exact ⟨S', rfl, rfl, HEq.rfl, forward_win _ _⟩
  obtain ⟨W, hA, hB, hρ, hw⟩ := hS' _ (renamed_game_eq e T D hb hk)
  obtain ⟨R, hRA, hRB, hRρ, hP, hL⟩ := RecoveryMainTex.projective_recovery D hb hk hq W
  rw [hw] at hL
  exact ⟨R, hRA.trans hA, hRB.trans hB, hRρ.trans hρ, hP, hL⟩

end Papers.LowTotalDegree.BCSHalting.SerializedProjectiveRecovery
