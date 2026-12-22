module

public import Papers.LowTotalDegree.BCSHalting.RecoverySharpConstant
public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecoveryEndpoint
public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierWireLaw
import Mathlib.Tactic

/-! Original-state sharp recovery at the actual adjustable branch weights,
including the serialized wire and literal parallel repetition. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableSharpRecovery

open Matrix Finset Cslib.Quantum QuantumParallelRepetition
open ThreeVariableVerifierCore LocalVerifierSampler RecoveryScore
open RecoveryBranchAssembly RecoveryLineAdapter RecoveryAffineDecoder RecoveryLineConditioning
open RecoveryIntegration (leftLineBit rightLineBit)
open AdjustableVerifierRecovery AdjustableVerifierSoundness
open SampledComparisonGame (Answer)
open scoped BigOperators ComplexOrder MatrixOrder

section Local

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

variable (D : AffineGameReuse.Data X Y k)
  {G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool}

/-- Keep one pair of local decoders for each question. Only the last
scalar step is different from the fixed-weight proof. -/
theorem recover_old_of_lines (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy G) (hq : 6400 ≤ Fintype.card F)
    (hL' : ∀ x l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR' : ∀ y l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * RecoverySharpConstant.constant * oldRejection D S := by
  have HL (x : X) : ∃ A : Line F (D.width x + 1) → Cslib.Quantum.POVM (F × F) S.Alice,
      (∑ l : Line F (D.width x + 1), EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (leftLineBit D S x l)) ≤
          sharpBlockConstant 3 * leftDelta D S x := by
    rw [leftDelta_factor]
    exact choose_line_decoders (Nat.zero_lt_succ _) _ _ _ (hL' x)
  have HR (y : Y) : ∃ A : Line F k → Cslib.Quantum.POVM (F × F) S.Alice,
      (∑ l : Line F k, EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (rightLineBit D S y l)) ≤
          sharpBlockConstant 3 * rightDelta D S y := by
    rw [rightDelta_factor]
    exact choose_line_decoders hk _ _ _ (hR' y)
  let N (v : Variable (F := F) D) := asLocalPOVM (S.bobMeasurement v)
  have hL (x : X) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (left D x (Fin.init p) (p (Fin.last _)) r))
        (RecoverySharpConstant.constant * leftDelta D S x)) := by
    obtain ⟨A, hA⟩ := HL x
    apply RecoverySharpConstant.wordLocal_from_punctured S.state.positive S.state.trace_one
      (Nat.zero_lt_succ _) hq A _ (leftLineBit D S x) _ hA
    intro l r z
    simp only [leftLineBit, address_pointIndex, leftAddress, Sum.elim_inl, N]
  have hR (y : Y) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (right D y p r)) (RecoverySharpConstant.constant * rightDelta D S y)) := by
    obtain ⟨A, hA⟩ := HR y
    apply RecoverySharpConstant.wordLocal_from_punctured S.state.positive S.state.trace_one
      hk hq A _ (rightLineBit D S y) _ hA
    intro l r z
    simp only [rightLineBit, address_pointIndex, rightAddress, Sum.elim_inl, N]
  let P := leftLocal_of_words S.state.positive D N (leftDelta D S) RecoverySharpConstant.constant
    (fun x => Classical.choice (hL x))
  let Q := rightLocal_of_words S.state.positive D N (rightDelta D S) RecoverySharpConstant.constant
    (fun y => Classical.choice (hR y))
  obtain ⟨E, H, hE, hH, h⟩ := same_state_old_recovery S.state.positive D
    (fun e => asLocalPOVM (S.aliceMeasurement e)) N (leftDelta D S) (rightDelta D S)
    RecoverySharpConstant.constant_ge_one (rightDelta_nonnegative D S) P Q
  exact ⟨recoveredStrategy D hb S E H, rfl, rfl, HEq.rfl,
    recoveredStrategy_projective D hb S E H hE hH, (recoveredStrategy_loss D hb S E H).trans_le h⟩


/-- Keep the original state with the manuscript's exact weight ratio and sharp local constant. -/
theorem recover_adjusted (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) (hq : 6400 ≤ Fintype.card F)
    (S : Strategy (verifier (F := F) D hb hk α hα hα₁))
    (hL' : ∀ x l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR' : ∀ y l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * RecoverySharpConstant.constant *
        ratio (α : ℝ) * (1 - S.winProbability) := by
  obtain ⟨T, hA, hB, hρ, hProj, hT⟩ := recover_old_of_lines D hb hk S hq hL' hR'
  refine ⟨T, hA, hB, hρ, hProj, hT.trans ?_⟩
  calc
    _ ≤ (1040 * RecoverySharpConstant.constant) * (ratio (α : ℝ) * (1 - S.winProbability)) :=
      mul_le_mul_of_nonneg_left (oldRejection_le D hb hk α hα hα₁ S)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1040)
          (zero_le_one.trans RecoverySharpConstant.constant_ge_one))
    _ = _ := by ring

end Local

section Actual

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

theorem projective_recovery (D : AffineGameReuse.Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (hq : 6400 ≤ Fintype.card F) (S : Strategy (verifier (F := F) D hb hk α hα hα₁)) :
    ∃ T : Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * RecoverySharpConstant.constant *
        ratio (α : ℝ) * (1 - S.winProbability) := by
  let _ : DecidableEq (Fin 2) := RecoveryBLRLine.instDecidableEqFinOfNatNat_papers
  have hn : 2 < Fintype.card F ^ 2 :=
    (show 2 < (6400 : ℕ) ^ 2 by decide).trans_le (Nat.pow_le_pow_left hq 2)
  apply recover_adjusted D hb hk α hα hα₁ hq S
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


end Actual

section Serialized

open AdjustableVerifierSerialization VerifierCodeRenaming VerifierSlopeRenaming

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b q : ℕ}

set_option synthInstance.maxSize 950 in
set_option maxHeartbeats 1500000 in
-- Retain the dependent row and variable types under the actual slope reindexing.
theorem serialized_recovery (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) (hq : 6400 ≤ Fintype.card F)
    (S : Strategy (ThreeVariableVerifierCore.game (rationalAt e T D hb hk α hα hα₁))) :
    ∃ R : Strategy (AffineGameReuse.asGame D hb),
      R.Alice = S.Alice ∧ R.Bob = S.Bob ∧ HEq R.state S.state ∧ GameDilation.IsProjective R ∧
      1 - R.winProbability ≤ 1040 * RecoverySharpConstant.constant *
        ratio (α : ℝ) * (1 - S.winProbability) := by
  let S' := forward (varPerm e D) S
  have hS' (G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool)
      (hG : ThreeVariableVerifierCore.game
        (sampler (varPerm e D) (rationalAt e T D hb hk α hα hα₁)) = G) :
      ∃ W : Strategy G, W.Alice = S.Alice ∧ W.Bob = S.Bob ∧ HEq W.state S.state ∧
        W.winProbability = S.winProbability := by
    subst G
    exact ⟨S', rfl, rfl, HEq.rfl, forward_win _ _⟩
  obtain ⟨W, hA, hB, hρ, hw⟩ := hS' _ (renamed_game_eq e T D hb hk α hα hα₁)
  obtain ⟨R, hRA, hRB, hRρ, hP, hL⟩ := projective_recovery D hb hk α hα hα₁ hq W
  rw [hw] at hL
  exact ⟨R, hRA.trans hA, hRB.trans hB, hRρ.trans hρ, hP, hL⟩

end Serialized

end Papers.LowTotalDegree.BCSHalting.AdjustableSharpRecovery
