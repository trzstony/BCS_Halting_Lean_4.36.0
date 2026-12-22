module

public import Papers.LowTotalDegree.SharpOneBitAnswers
public import Papers.LowTotalDegree.BCSHalting.BaseRepeatedProjectiveRecovery
import Mathlib.Tactic

/-! The exact December manuscript constant for original-state projective
recovery, including the literal parallel repetition associated with the wire. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoverySharpConstant

open Matrix Finset Cslib.Quantum ThreeVariableVerifierCore LocalVerifierSampler
open RecoveryReadout RecoveryDistance RecoveryComparison RecoveryMaskMarginals
open RecoveryLineAdapter RecoveryLineConditioning RecoveryBranchAssembly RecoveryNonzeroTrace
open RecoveryAffineDecoder RecoveryScore SampledComparisonGame
open QuantumParallelRepetition
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

/-- The manuscript's B = 2(12K + 9)K₃. -/
noncomputable def constant : ℝ :=
  2 * (12 * sharpBlockConstant 100 + 9) * sharpBlockConstant 3

theorem constant_ge_one : 1 ≤ constant := by
  norm_num [constant, sharpBlockConstant]

section Local

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Point" => Fin n → F
local notation "NZ" => ThreeVariableVerifierCore.TraceIndex F

/-- The sharp one-bit corollary in the actual nonzero-trace experiment, without paying an
extra constant. The factor cancelling the dummy trace row is exact. -/
theorem wordLocal_of_lineLoss {ρ : Density} (hρ : ρ.PosSemidef) (hρ₁ : ρ.trace = 1)
    (hn : 1 ≤ n) (hq : 3 ≤ Fintype.card F) (R : ℝ) (hR : 1 ≤ R)
    (hcl : EndToEnd.Classical (EndToEnd.code F n 1) EndToEnd.lineLaw R)
    (A : Finset Point → Cslib.Quantum.POVM (Word F n) ι)
    (M : Point → ThreeVariableVerifierCore.TraceIndex F → Cslib.Quantum.POVM Bool κ)
    (hLegal : ∀ B, EndToEnd.lineLaw B ≠ 0 →
      ∀ g, ¬EndToEnd.Legal (EndToEnd.code F n 1) B g → (A B).effect g = 0)
    {δ : ℝ} (hδ : lineLoss ρ A M ≤ δ) :
    Nonempty (WordLocal ρ M ((12 * sharpBlockConstant R + 9) * δ)) := by
  have hk : 0 ≤ 12 * sharpBlockConstant R + 9 := by
    unfold sharpBlockConstant
    positivity
  have hδ₀ : 0 ≤ δ := (lineLoss_nonneg hρ hn A M).trans hδ
  obtain ⟨P, Q, hP, hQ, hp, hq', hpred, hagree, _⟩ :=
    SharpOneBitAnswers.sharp_line_soundness hρ hρ₁ F n 1 hn hq R hR hcl A (extendBob M) hLegal
      (SharpOneBitAnswers.separating_of_orthogonal (full_sign_law (F := F)))
  rw [lineLoss_extend hρ A M] at hpred hagree
  rw [word_prediction_extend hρ P M] at hpred
  have hp' : rate F * (𝔼 r : ThreeVariableVerifierCore.TraceIndex F, 𝔼 p : Point,
      disagree ρ P (M p r) (fun w => traceBit r.val (w p)) id) ≤
      rate F * ((12 * sharpBlockConstant R + 9) * δ) := by
    rw [mul_left_comm]
    exact hpred.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hδ (rate_pos (F := F)).le) hk)
  have hK' : 0 ≤ 4 * sharpBlockConstant R := by unfold sharpBlockConstant; positivity
  have ha₀ : prob ρ P Q (· ≠ ·) ≤ (4 * sharpBlockConstant R) * δ := by
    apply hagree.trans
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hδ (rate_pos (F := F)).le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (rate_le_one (F := F)) hδ₀)) hK'
  have ha' : prob ρ P Q (· ≠ ·) ≤ (12 * sharpBlockConstant R + 9) * δ :=
    ha₀.trans (mul_le_mul_of_nonneg_right (by
    unfold sharpBlockConstant
    nlinarith only [hR]) hδ₀)
  exact ⟨⟨P, Q, hP, hQ, hp, hq', ha', (mul_le_mul_iff_of_pos_left rate_pos).mp hp'⟩⟩

/-- Local recovery from the punctured decoder, at the paper's
absolute classical decoding constant and without extra trace losses. -/
theorem wordLocal_from_punctured {ρ : Density} (hρ : ρ.PosSemidef)
    (hρ₁ : ρ.trace = 1) (hn : 0 < n) (hq : 6400 ≤ Fintype.card F)
    (A : Line F n → Cslib.Quantum.POVM (F × F) ι)
    (M : Point → NZ → Cslib.Quantum.POVM Bool κ)
    (B : Line F n → Index F → Cslib.Quantum.POVM Bool κ)
    (hB : ∀ l r z, B l (pointIndex r z) = M (point l z) r) {K₃ δ : ℝ}
    (hdec : (∑ l : Line F n, EndToEnd.lineLaw l.val * puncturedLoss ρ (A l) (B l)) ≤ K₃ * δ) :
    Nonempty (RecoveryAffineDecoder.WordLocal ρ M
      ((2 * (12 * sharpBlockConstant 100 + 9) * K₃) * δ)) := by
  have hq' : 3 ≤ Fintype.card F := by omega
  have hcl : EndToEnd.Classical (EndToEnd.code F n 1) EndToEnd.lineLaw 100 :=
    EndToEnd.affine_line_classical_absolute (show 1 ≤ n from hn) (by omega)
  have hl := (line_loss_le_punctured hρ hn A M B hB).trans
    (mul_le_mul_of_nonneg_left hdec (by norm_num))
  have hw := wordLocal_of_lineLoss hρ hρ₁
    (show 1 ≤ n from hn) hq' 100 (by norm_num) hcl (affineLinePOVM hn A) M
    (affineLinePOVM_legal hn A) hl
  rwa [show (12 * sharpBlockConstant 100 + 9) * (2 * (K₃ * δ)) =
    (2 * (12 * sharpBlockConstant 100 + 9) * K₃) * δ by ring] at hw


end Local

section Recovery

open RecoveryIntegration (leftLineBit rightLineBit)

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

variable (D : AffineGameReuse.Data X Y k)

set_option maxHeartbeats 800000 in
-- Elaborate both dependent families over the literal mixed strategy.
/-- The two remaining inputs are exactly the intercept/slope guarantees
from applying the punctured block theorem on the actual local questions. -/
theorem recover_from_actual_punctured (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk))
    (hq : 6400 ≤ Fintype.card F)
    (HL : ∀ x, ∃ A : Line F (D.width x + 1) → Cslib.Quantum.POVM (F × F) S.Alice,
      (∑ l : Line F (D.width x + 1), EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (leftLineBit D S x l)) ≤
          sharpBlockConstant 3 * leftDelta D S x)
    (HR : ∀ y, ∃ A : Line F k → Cslib.Quantum.POVM (F × F) S.Alice,
      (∑ l : Line F k, EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (rightLineBit D S y l)) ≤
          sharpBlockConstant 3 * rightDelta D S y) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  let N (v : Variable (F := F) D) := asLocalPOVM (S.bobMeasurement v)
  have hL (x : X) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (left D x (Fin.init p) (p (Fin.last _)) r))
        (constant * leftDelta D S x)) := by
    obtain ⟨A, hA⟩ := HL x
    apply wordLocal_from_punctured S.state.positive S.state.trace_one
      (Nat.zero_lt_succ _) hq A _ (leftLineBit D S x) _ hA
    intro l r z
    simp only [leftLineBit, address_pointIndex, leftAddress, Sum.elim_inl, N]
  have hR (y : Y) :
      Nonempty (WordLocal (ι := S.Alice) S.state.matrix
        (fun p r => N (right D y p r)) (constant * rightDelta D S y)) := by
    obtain ⟨A, hA⟩ := HR y
    apply wordLocal_from_punctured S.state.positive S.state.trace_one
      hk hq A _ (rightLineBit D S y) _ hA
    intro l r z
    simp only [rightLineBit, address_pointIndex, rightAddress, Sum.elim_inl, N]
  exact mainTex_projective_recovery D hb hk S constant_ge_one
    (leftLocal_of_words S.state.positive D N (leftDelta D S) constant
      (fun x => Classical.choice (hL x)))
    (rightLocal_of_words S.state.positive D N (rightDelta D S) constant
      (fun y => Classical.choice (hR y)))

/-- Given the two applications of the punctured block theorem at each
fixed line, the manuscript's same-state recovery follows without any
assumed local average identity or synthetic score. -/
theorem recover_from_fixed_lines (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk))
    (hq : 6400 ≤ Fintype.card F)
    (hL : ∀ x l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR : ∀ y l, ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  apply recover_from_actual_punctured D hb hk S hq
  · intro x
    rw [leftDelta_factor]
    exact choose_line_decoders (Nat.zero_lt_succ _) _ _ _ (hL x)
  · intro y
    rw [rightDelta_factor]
    exact choose_line_decoders hk _ _ _ (hR y)

end Recovery

section Fixed

open RecoveryIntegration (leftLineBit rightLineBit)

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


end Fixed

section Serialized

open SerializedRevisedVerifier VerifierCodeRenaming VerifierSlopeRenaming

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b q : ℕ}

set_option synthInstance.maxSize 900 in
-- Both strategy types use the same finite dependent answer alphabets.
set_option maxHeartbeats 1600000 in
-- Transport only the question names, retaining the literal state matrix.
theorem projective_recovery_serialized (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (D : AffineGameReuse.Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (hq : 6400 ≤ Fintype.card F)
    (S : Strategy (game (rational e T D hb hk))) :
    ∃ R : Strategy (AffineGameReuse.asGame D hb),
      R.Alice = S.Alice ∧ R.Bob = S.Bob ∧ HEq R.state S.state ∧ GameDilation.IsProjective R ∧
      1 - R.winProbability ≤ 52000 * constant * (1 - S.winProbability) := by
  let S' := forward (varPerm e D) S
  have hS' (G : Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool)
      (hG : game (sampler (varPerm e D) (rational e T D hb hk)) = G) :
      ∃ W : Strategy G, W.Alice = S.Alice ∧ W.Bob = S.Bob ∧ HEq W.state S.state ∧
        W.winProbability = S.winProbability := by
    subst G
    exact ⟨S', rfl, rfl, HEq.rfl, forward_win _ _⟩
  obtain ⟨W, hA, hB, hρ, hw⟩ := hS' _ (renamed_game_eq e T D hb hk)
  obtain ⟨R, hRA, hRB, hRρ, hP, hL⟩ := projective_recovery D hb hk hq W
  rw [hw] at hL
  exact ⟨R, hRA.trans hA, hRB.trans hB, hRρ.trans hρ, hP, hL⟩


end Serialized

section Repeated

open AffineGameReuse BaseGame BaseToRevisedVerifier RepeatedAffineData VerifierPerfectBits

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
variable (D : Layout X V)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] {q : ℕ}

set_option synthInstance.maxSize 980 in
-- Keep the common repeated affine and ordinary question types definitionally equal.
theorem recover_serialized_repetition (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (hq : 6400 ≤ Fintype.card F)
    (W : Strategy (FixedWireLink.representedGame e T D C g hC hg)) :
    ∃ S : Strategy ((BaseGame.game D).repeat (copyCount V C g)),
      S.Alice = W.Alice ∧ S.Bob = W.Bob ∧ HEq S.state W.state ∧ GameDilation.IsProjective S ∧
      1 - S.winProbability ≤ 52000 * constant * (1 - W.winProbability) := by
  obtain ⟨U, hUA, hUB, hUρ, hUP, hUL⟩ := projective_recovery_serialized e T
    (FixedWireLink.repeated D C g) (repeatedWidth D) (copyCount_pos C g hC hg) hq W
  obtain ⟨S, hSA, hSB, hSρ, hSP, hSL⟩ :=
    BaseRepeatedProjectiveRecovery.to_repeated_base D (copyCount V C g) U hUP
  exact ⟨S, hSA.trans hUA, hSB.trans hUB, hSρ.trans hUρ, hSP,
    (sub_le_sub_left hSL 1).trans hUL⟩


end Repeated

end Papers.LowTotalDegree.BCSHalting.RecoverySharpConstant
