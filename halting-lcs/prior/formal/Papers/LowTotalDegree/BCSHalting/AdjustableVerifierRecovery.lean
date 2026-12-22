module

public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSoundness
public import Papers.LowTotalDegree.BCSHalting.RecoveryBranchAssembly

/-! Original-state recovery for arbitrary rational branch weights. The
decoder itself is unchanged; only the exact old/new rejection ratio varies. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecovery

open Matrix Finset Cslib.Quantum ThreeVariableVerifierCore LocalVerifierSampler
open RecoveryReadout RecoveryConcreteComparison RecoveryComparison RecoveryWeights
open RecoveryAffineDecoder RecoveryScore RecoveryLineAdapter RecoveryLineConditioning
open RecoveryIntegration RecoveryFinal RecoveryBranchAssembly
open SampledComparisonGame ConcreteComparisonVerifier StrategyMatrix
open AdjustableVerifierSoundness ReweightedVerifierSoundness ComparisonAdjustableGap
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder

section Raw

variable {F X Y ι κ : Type}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : ℕ}

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ
local notation "Bit" => ZMod 2

theorem same_state_old_recovery {ρ : Density} (hρ : ρ.PosSemidef)
    (D : AffineGameReuse.Data X Y k)
    (M : Equation (Variable (F := F) D) → POVM Answer ι)
    (N : Variable (F := F) D → POVM Bool κ) (δx : X → ℝ) (δy : Y → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hδy : ∀ y, 0 ≤ δy y)
    (P : LeftLocal ρ D N δx K) (Q : RightLocal ρ D N δy K) :
    ∃ (E : ∀ x, POVM (Fin (D.width x) → Bit) ι) (H : Y → POVM (Fin k → Bit) κ),
      (∀ x, EndToEnd.IsProjPOVM (E x)) ∧ (∀ y, EndToEnd.IsProjPOVM (H y)) ∧
      averagePairs D (fun x y => prob ρ (E x) (H y)
        (fun a b => b ≠ D.linear x y *ᵥ a + D.offset x y)) ≤
          1040 * K * oldLoss (averagePairs D (fun x _ => δx x))
            (averagePairs D (fun _ y => δy y)) (averagePairs D (compLoss ρ D M N)) := by
  obtain ⟨φ, hφ⟩ := exists_readout (F := F)
  let E x := mapOutcome (fun (a : LeftCoeffs F (Fin (D.width x))) (i : Fin (D.width x)) =>
    φ (a.1 i)) (P.alice x)
  let H y := mapOutcome (fun (b : RightCoeffs F (Fin k)) (i : Fin k) =>
    φ (b.1 i)) (Q.bob y)
  refine ⟨E, H, fun x => mapOutcome_isProj _ _ (P.alice_projective x),
    fun y => mapOutcome_isProj _ _ (Q.bob_projective y), ?_⟩
  have hlink (x : X) (y : Y) :
      prob ρ (E x) (H y) (fun a b => b ≠ D.linear x y *ᵥ a + D.offset x y) ≤
        10 * (13 * (K * δx x) + 2 * (K * δy y) + 9 * compLoss ρ D M N x y) := by
    have hg := grouped_coefficients hρ φ hφ (P.alice x) (Q.bob y)
      (P.alice_projective x) (Q.bob_projective y) Prod.fst Prod.fst (D.linear x y) (D.offset x y)
    exact hg.2.2.trans (same_state_field_pair hρ D M N x y (P.alice x) (P.bob x)
      (Q.alice y) (Q.bob y) id id (P.agree x) (Q.agree y) (P.predicts x) (Q.predicts y))
  have hl := averagePairs_mono D hlink
  simp only [averagePairs_add, averagePairs_mul] at hl
  have hyNonnegative : 0 ≤ averagePairs D (fun _ y => δy y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (by exact_mod_cast D.nonnegative x y) (hδy y)
  have hcNonnegative : 0 ≤ averagePairs D (compLoss ρ D M N) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
      (by exact_mod_cast D.nonnegative x y)
      (by unfold compLoss; linarith only [unrepaired_nonneg hρ D M N x y 0,
        unrepaired_nonneg hρ D M N x y 1, unrepaired_nonneg hρ D M N x y 2])
  refine le_trans ?_ (rejected_le_old hyNonnegative hcNonnegative hK)
  linarith only [hl]

end Raw

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {k b : ℕ}

variable (D : AffineGameReuse.Data X Y k)
  {G : QuantumParallelRepetition.Game (Equation (Variable (F := F) D))
    (Variable (F := F) D) Answer Bool}

noncomputable def oldRejection (S : QuantumParallelRepetition.Strategy G) : ℝ :=
  oldLoss (averagePairs D (fun x _ => leftDelta D S x))
    (averagePairs D (fun _ y => rightDelta D S y))
    (averagePairs D (compLoss S.state.matrix D (fun e => asLocalPOVM (S.aliceMeasurement e))
      (fun v => asLocalPOVM (S.bobMeasurement v))))

/-- Keep one pair of local decoders for each question. Only the last
scalar step is different from the fixed-weight proof. -/
theorem recover_old_of_lines (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy G) (hq : 6400 ≤ Fintype.card F)
    (hL' : ∀ x l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR' : ∀ y l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * constant * oldRejection D S := by
  have HL (x : X) : ∃ A : Line F (D.width x + 1) → POVM (F × F) S.Alice,
      (∑ l : Line F (D.width x + 1), EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (leftLineBit D S x l)) ≤
          sharpBlockConstant 3 * leftDelta D S x := by
    rw [leftDelta_factor]
    exact choose_line_decoders (Nat.zero_lt_succ _) _ _ _ (hL' x)
  have HR (y : Y) : ∃ A : Line F k → POVM (F × F) S.Alice,
      (∑ l : Line F k, EndToEnd.lineLaw l.val *
        puncturedLoss S.state.matrix (A l) (rightLineBit D S y l)) ≤
          sharpBlockConstant 3 * rightDelta D S y := by
    rw [rightDelta_factor]
    exact choose_line_decoders hk _ _ _ (hR' y)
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
  let P := leftLocal_of_words S.state.positive D N (leftDelta D S) constant
    (fun x => Classical.choice (hL x))
  let Q := rightLocal_of_words S.state.positive D N (rightDelta D S) constant
    (fun y => Classical.choice (hR y))
  obtain ⟨E, H, hE, hH, h⟩ := same_state_old_recovery S.state.positive D
    (fun e => asLocalPOVM (S.aliceMeasurement e)) N (leftDelta D S) (rightDelta D S)
    constant_ge_one (rightDelta_nonnegative D S) P Q
  exact ⟨recoveredStrategy D hb S E H, rfl, rfl, HEq.rfl,
    recoveredStrategy_projective D hb S E H hE hH, (recoveredStrategy_loss D hb S E H).trans_le h⟩

/-- Largest old/new branch probability ratio, as stated in the paper. -/
noncomputable def ratio (α : ℝ) : ℝ := max (1 / (4 * α)) (3 / (4 * (1 - α)))

theorem ratio_fixed : ratio (1 / 200) = 50 := by norm_num [ratio]

theorem oldRejection_le (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (S : QuantumParallelRepetition.Strategy (verifier (F := F) D hb hk α hα hα₁)) :
    oldRejection D S ≤ ratio (α : ℝ) * (1 - S.winProbability) := by
  rw [oldRejection, left_rejection D S, right_rejection D hk S, comparison_rejection D hb S]
  rw [winProbability_eq D hb hk α hα hα₁ S]
  have hr := recovery_weight_ratio (α : ℝ) (1 - comparisonScore D hb S)
    (1 - score (leftSampler D) S) (1 - score (rightSampler D hk) S)
    (by exact_mod_cast hα) (by exact_mod_cast hα₁)
    (sub_nonneg.mpr (score_le_one (sampler D hb) S))
    (sub_nonneg.mpr (score_le_one _ S)) (sub_nonneg.mpr (score_le_one _ S))
  unfold oldLoss ratio
  convert hr using 1 <;> ring

/-- Linear projective recovery on the original state and spaces, with the
exact adjustable old/new weight ratio. -/
theorem projective_recovery_of_lines (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) (hq : 6400 ≤ Fintype.card F)
    (S : QuantumParallelRepetition.Strategy (verifier (F := F) D hb hk α hα hα₁))
    (hL' : ∀ x l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (leftLineBit D S x l) ≤
        sharpBlockConstant 3 * leftLineLoss D S x l)
    (hR' : ∀ y l, ∃ A : POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A (rightLineBit D S y l) ≤
        sharpBlockConstant 3 * rightLineLoss D S y l) :
    ∃ T : QuantumParallelRepetition.Strategy (AffineGameReuse.asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 1040 * constant * ratio (α : ℝ) * (1 - S.winProbability) := by
  obtain ⟨T, hA, hB, hstate, hP, h⟩ := recover_old_of_lines D hb hk S hq hL' hR'
  refine ⟨T, hA, hB, hstate, hP, h.trans ?_⟩
  have hc : 0 ≤ (1040 : ℝ) * constant := by linarith only [constant_ge_one]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (oldRejection_le D hb hk α hα hα₁ S) hc

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRecovery
