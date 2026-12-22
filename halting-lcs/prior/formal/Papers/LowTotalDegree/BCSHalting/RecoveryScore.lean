module

public import Papers.LowTotalDegree.BCSHalting.RecoveryFinal
public import Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness
import Mathlib.Tactic

/-! Link the recovery's probability estimates to the scores of the actual
upstream-style verifier. All measurements are on the given density. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryScore

open Finset Matrix ThreeVariableVerifierCore SampledComparisonGame
open ConcreteComparisonVerifier RecoveryConcreteComparison RecoveryFinal
open RecoveryMaskMarginals (expect_eq_inv_sum joint_expect)
open MixedBlock (prob)
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

variable (D : AffineGameReuse.Data X Y k)
  {G : QuantumParallelRepetition.Game (Equation (Variable (F := F) D))
    (Variable (F := F) D) Answer Bool}

/-- View a strategy measurement in the POVM convention of the local decoding lemmas. -/
def asLocalPOVM {T d : Type} [Fintype T] [Fintype d] [DecidableEq d]
    (M : QuantumParallelRepetition.POVM T d) : Cslib.Quantum.POVM T d :=
  ⟨M.effect, M.positive, M.complete⟩

/-- View a local decoder in the strategy convention, with no change to its operators. -/
def asGamePOVM {T d : Type} [Fintype T] [Fintype d] [DecidableEq d]
    (M : Cslib.Quantum.POVM T d) : QuantumParallelRepetition.POVM T d :=
  ⟨M.effect, M.posSemidef, M.sum_effect⟩

omit [Algebra (ZMod 2) F] in
open scoped Classical in
/-- The source and target implementations differ only by cyclic placement
of the density inside the trace. -/
theorem prob_eq_sum (S : QuantumParallelRepetition.Strategy G)
    (e : Equation (Variable (F := F) D)) (v : Variable (F := F) D)
    (bad : Answer → Bool → Prop) :
    prob S.state.matrix (asLocalPOVM (S.aliceMeasurement e))
      (asLocalPOVM (S.bobMeasurement v)) bad =
        ∑ a, ∑ d, if bad a d then S.outcomeProbability e v a d else 0 := by
  classical
  unfold prob QuantumParallelRepetition.Strategy.outcomeProbability
    QuantumParallelRepetition.Strategy.jointEffect
  simp only [asLocalPOVM, Matrix.trace_mul_comm S.state.matrix]

noncomputable def reject (S : QuantumParallelRepetition.Strategy G)
    (e : Equation (Variable (F := F) D)) (v : Variable (F := F) D) : ℝ :=
  prob S.state.matrix (asLocalPOVM (S.aliceMeasurement e))
    (asLocalPOVM (S.bobMeasurement v)) (fun a b => accept e v a b ≠ true)

omit [Algebra (ZMod 2) F] in
theorem reject_eq_one_sub (S : QuantumParallelRepetition.Strategy G)
    (e : Equation (Variable (F := F) D)) (v : Variable (F := F) D) :
    reject D S e v = 1 - pairScore S e v := by
  rw [reject, prob_eq_sum, ← S.outcomeProbability_normalized e v]
  unfold pairScore
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases h : accept e v a b = true <;> simp [h]

omit [Algebra (ZMod 2) F] in
/-- The rejection probability of any of the verifier's branches, using
its stated mass and public questions. -/
theorem sampler_rejection {T : Type} [Fintype T] (S : QuantumParallelRepetition.Strategy G)
    (M : Sampler T (Variable (F := F) D)) :
    (∑ t, M.mass t * reject D S (M.row t) ((M.row t).1 (M.slot t))) =
      1 - ReweightedVerifierSoundness.score M S := by
  simp only [reject_eq_one_sub, mul_sub, mul_one, sum_sub_distrib,
    M.normalized, ReweightedVerifierSoundness.score]

omit [Fintype F] [DecidableEq F] in
/-- Injectivity for the actual (unpadded) three-variable equation. -/
theorem actual_injective (hb : ∀ x, D.width x ≤ b)
    (x : X) (y : Y) (m : RecoveryConcreteComparison.Mask (F := F) D x) :
    Function.Injective (equation D x y m).1 := by
  let h' (i : Fin b) : F := if hi : i.val < D.width x then m.2.2.2 ⟨i.val, hi⟩ else 0
  have hr : UniformMaskPrefix.restrict (hb x) h' = m.2.2.2 := by
    funext i
    simp only [UniformMaskPrefix.restrict, h', Fin.val_castLE, dite_eq_left i.isLt]
  have he := sendRow_eq_actualRow D hb (m.1, m.2.1) x y h' m.2.2.1
  rw [hr] at he
  rw [← show sendRow D hb (m.1, m.2.1) ((x, y), h', m.2.2.1) = equation D x y m from he]
  exact sendRow_injective _ _ _ _

/-- Measuring a concrete row and one variable agrees exactly with the
corresponding raw (unrepaired) slot loss. -/
theorem reject_actual_slot (hb : ∀ x, D.width x ≤ b)
    (S : QuantumParallelRepetition.Strategy G) (x : X) (y : Y)
    (m : RecoveryConcreteComparison.Mask (F := F) D x) (i : Fin 3) :
    reject D S (equation D x y m) ((equation D x y m).1 i) =
      prob S.state.matrix (asLocalPOVM (S.aliceMeasurement (equation D x y m)))
        (asLocalPOVM (S.bobMeasurement ((equation D x y m).1 i)))
          (fun a d => ¬ (parity3 a = (equation D x y m).2 ∧ responseAtSlot a i = d)) := by
  simp only [reject, accept_slot_eq _ (actual_injective D hb x y m), ne_eq, decide_eq_true_eq]


section Fubini

open RecoveryComparison (avg)

variable {T U : Type} [Fintype T] [Fintype U]

theorem avg_commute (p : T → ℝ) (q : U → ℝ) (f : T → U → ℝ) :
    avg p (fun t => avg q (f t)) = avg q (fun u => avg p (fun t => f t u)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem avg_averagePairs (p : T → ℝ) (f : T → X → Y → ℝ) :
    avg p (fun i => averagePairs D (f i)) =
      averagePairs D (fun x y => avg p (fun i => f i x y)) := by
  simp only [avg, averagePairs, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

end Fubini

open RecoveryComparison (avg)

omit [Algebra (ZMod 2) F] in
private theorem outer_avg (f : Outer F → ℝ) :
    avg outerMass f = 𝔼 r : TraceIndex F, 𝔼 t : F, f (r, t) := by
  simp only [avg, Fintype.sum_prod_type, outerMass, expect_eq_inv_sum]
  simp only [mul_sum, mul_assoc]

/-- The original comparison-branch rejection is the repeated-question
average of the three unrepaired slot probabilities. -/
theorem comparison_rejection (hb : ∀ x, D.width x ≤ b)
    (S : QuantumParallelRepetition.Strategy G) :
    averagePairs D (compLoss S.state.matrix D (fun e => asLocalPOVM (S.aliceMeasurement e))
      (fun v => asLocalPOVM (S.bobMeasurement v))) = 1 - comparisonScore D hb S := by
  let v (o : Outer F) (i : Fin 3) (x : X) (y : Y) :=
    𝔼 s : Fin k → F, 𝔼 h : Fin (D.width x) → F,
      reject D S (equation D x y (o.1, o.2, s, h)) ((equation D x y (o.1, o.2, s, h)).1 i)
  let q (_ : Fin 3) : ℝ := 1 / 3
  have hsam := sampler_exact D hb (reject D S)
  rw [sampler_rejection D S (sampler D hb)] at hsam
  change 1 - comparisonScore D hb S = _ at hsam
  have hh : 1 - comparisonScore D hb S =
      avg outerMass (fun o => avg q (fun i => averagePairs D (v o i))) := by
    rw [hsam]
    simp only [avg, q, ← mul_sum, averagePairs, v, expect_eq_inv_sum, equation]
  rw [hh, avg_commute]
  simp only [avg_averagePairs]
  refine congrArg (averagePairs D) (funext fun x => funext fun y => ?_)
  have hslot (i : Fin 3) :
      avg outerMass (fun o => v o i x y) =
        unrepaired S.state.matrix D (fun e => asLocalPOVM (S.aliceMeasurement e))
          (fun v => asLocalPOVM (S.bobMeasurement v)) x y i := by
    simp only [outer_avg, v, unrepaired, joint_expect, reject_actual_slot D hb S]
  change _ = ∑ i, q i * avg outerMass (fun o => v o i x y)
  simp only [q, hslot, compLoss, ← mul_sum, Fin.sum_univ_three]
  ring


open LocalVerifierSampler

/-- Rejection of the actual local-x experiment conditional on x alone. -/
noncomputable def leftDelta [CharP F 2] (S : QuantumParallelRepetition.Strategy G) (x : X) : ℝ :=
  𝔼 a : Draw F (D.width x + 1),
    let e := LocalVerifierSampler.equation a.1 a.2.1 (leftAddress D x a.1.val)
    reject D S e (e.1 a.2.2)

/-- Rejection of the actual local-y experiment conditional on y alone. -/
noncomputable def rightDelta [CharP F 2] (S : QuantumParallelRepetition.Strategy G) (y : Y) : ℝ :=
  𝔼 a : Draw F k,
    let e := LocalVerifierSampler.equation a.1 a.2.1 (rightAddress D y a.1.val)
    reject D S e (e.1 a.2.2)

omit [Algebra (ZMod 2) F] in
theorem rightDelta_nonnegative [CharP F 2]
    (S : QuantumParallelRepetition.Strategy G) (y : Y) : 0 ≤ rightDelta D S y := by
  simp only [rightDelta, expect_eq_inv_sum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun a _ =>
    RecoveryDistance.prob_nonneg S.state.positive _ _ _)

omit [Algebra (ZMod 2) F] in
theorem left_rejection [CharP F 2] (S : QuantumParallelRepetition.Strategy G) :
    averagePairs D (fun x _ => leftDelta D S x) =
      1 - ReweightedVerifierSoundness.score (leftSampler D) S := by
  rw [← sampler_rejection D S (leftSampler D), Fintype.sum_sigma]
  simp only [averagePairs, leftSampler, leftDelta, expect_eq_inv_sum, drawMass,
    ← sum_mul, xMass, mul_assoc, ← mul_sum]
  simp only [mul_sum]

omit [Algebra (ZMod 2) F] in
theorem right_rejection [CharP F 2] (hk : 0 < k) (S : QuantumParallelRepetition.Strategy G) :
    averagePairs D (fun _ y => rightDelta D S y) =
      1 - ReweightedVerifierSoundness.score (rightSampler D hk) S := by
  rw [← sampler_rejection D S (rightSampler D hk), Fintype.sum_prod_type, averagePairs, sum_comm]
  simp only [rightSampler, rightDelta, expect_eq_inv_sum, drawMass,
    ← sum_mul, yMass, mul_assoc, ← mul_sum]

/-- The loss from the quantitative recovery estimate is exactly the
reweighted original verifier rejection probability. -/
theorem newLoss_eq [CharP F 2] (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk)) :
    RecoveryWeights.newLoss (averagePairs D (fun x _ => leftDelta D S x))
      (averagePairs D (fun _ y => rightDelta D S y))
      (averagePairs D (compLoss S.state.matrix D (fun e => asLocalPOVM (S.aliceMeasurement e))
        (fun v => asLocalPOVM (S.bobMeasurement v)))) = 1 - S.winProbability := by
  rw [left_rejection D S, right_rejection D hk S, comparison_rejection D hb S]
  have hs : S.winProbability =
      (199 / 200) * comparisonScore D hb S +
      (1 / 400) * ReweightedVerifierSoundness.score (leftSampler D) S +
      (1 / 400) * ReweightedVerifierSoundness.score (rightSampler D hk) S := by
    have h := ThreeVariableVerifierCore.score_eq
      (ReweightedVerifierSoundness.revised D hb (leftSampler (F := F) D)
        (rightSampler D hk)) S
    exact h.trans (ReweightedVerifierSoundness.score_mix S (sampler D hb) (leftSampler D)
      (rightSampler D hk) (199 / 200) (1 / 400) (1 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [hs, RecoveryWeights.newLoss]
  ring


open AffineGameReuse StrategyMatrix

/-- Install the projective recovered POVMs in the actual repeated-game
model, keeping the input state and both local types literally unchanged. -/
noncomputable def recoveredStrategy (hb : ∀ x, D.width x ≤ b)
    (S : QuantumParallelRepetition.Strategy G)
    (E : ∀ x, Cslib.Quantum.POVM (Fin (D.width x) → ZMod 2) S.Alice)
    (H : Y → Cslib.Quantum.POVM (Fin k → ZMod 2) S.Bob) :
    QuantumParallelRepetition.Strategy (asGame D hb) where
  Alice := S.Alice
  Bob := S.Bob
  alice_fintype := S.alice_fintype
  bob_fintype := S.bob_fintype
  alice_decidableEq := S.alice_decidableEq
  bob_decidableEq := S.bob_decidableEq
  state := S.state
  aliceMeasurement x := asGamePOVM (mapOutcome padBits (E x))
  bobMeasurement y := asGamePOVM (H y)

omit [Algebra (ZMod 2) F] in
theorem recoveredStrategy_projective (hb : ∀ x, D.width x ≤ b)
    (S : QuantumParallelRepetition.Strategy G)
    (E : ∀ x, Cslib.Quantum.POVM (Fin (D.width x) → ZMod 2) S.Alice)
    (H : Y → Cslib.Quantum.POVM (Fin k → ZMod 2) S.Bob)
    (hE : ∀ x, EndToEnd.IsProjPOVM (E x)) (hH : ∀ y, EndToEnd.IsProjPOVM (H y)) :
    GameDilation.IsProjective (recoveredStrategy D hb S E H) :=
  ⟨fun x => mapOutcome_isProj _ _ (hE x), hH⟩

omit [Algebra (ZMod 2) F] in
theorem recoveredStrategy_loss (hb : ∀ x, D.width x ≤ b)
    (S : QuantumParallelRepetition.Strategy G)
    (E : ∀ x, Cslib.Quantum.POVM (Fin (D.width x) → ZMod 2) S.Alice)
    (H : Y → Cslib.Quantum.POVM (Fin k → ZMod 2) S.Bob) :
    1 - (recoveredStrategy D hb S E H).winProbability =
      averagePairs D (fun x y => prob S.state.matrix (E x) (H y)
        (fun a d => d ≠ D.linear x y *ᵥ a + D.offset x y)) := by
  classical
  let T := recoveredStrategy D hb S E H
  have he (x : X) (y : Y) :
      1 - (∑ a, ∑ d, if (asGame D hb).predicate x y a d = true then
        T.outcomeProbability x y a d else 0) =
        prob S.state.matrix (mapOutcome padBits (E x)) (H y)
          (fun a d => d ≠ D.signedAnswer x y (restrictBits (hb x) a)) := by
    rw [← T.outcomeProbability_normalized x y, prob]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    have hp : T.outcomeProbability x y a d =
        (((mapOutcome padBits (E x)).effect a ⊗ₖ (H y).effect d) * S.state.matrix).trace.re := by
      rw [QuantumParallelRepetition.Strategy.outcomeProbability, Matrix.trace_mul_comm]
      rfl
    rw [hp]
    by_cases hv : d = D.signedAnswer x y (restrictBits (hb x) a)
    · simp [asGame, hv]
    · simp [asGame, hv, Ne.symm hv]
  have hp (x : X) (y : Y) :
      prob S.state.matrix (mapOutcome padBits (E x)) (H y)
          (fun a d => d ≠ D.signedAnswer x y (restrictBits (hb x) a)) =
      prob S.state.matrix (E x) (H y) (fun a d => d ≠ D.linear x y *ᵥ a + D.offset x y) := by
    have h := RecoveryDistance.prob_map S.state.positive (E x) (H y) padBits id
      (fun a d => d ≠ D.signedAnswer x y (restrictBits (hb x) a))
    have hm (a : Fin (D.width x) → ZMod 2) :
        D.signedAnswer x y a = D.linear x y *ᵥ a + D.offset x y := rfl
    simpa only [mapOutcome_id, id_eq, restrictBits_padBits, hm] using h
  have hn := (asGame D hb).weight_normalized
  change 1 - T.winProbability = _
  rw [← hn]
  unfold QuantumParallelRepetition.Strategy.winProbability averagePairs
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hw : (asGame D hb).questionWeight x y = (D.weight x y : ℝ) := rfl
  rw [← hp x y, ← he x y, hw, mul_sub, mul_one]

/-- The quantitative original-state projective strategy of Section 9 once
the two local samplers' projective decoding lemmas supply P and Q. -/
theorem mainTex_projective_recovery [CharP F 2] (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (S : QuantumParallelRepetition.Strategy
      (ReweightedVerifierSoundness.mainTexVerifier (F := F) D hb hk))
    {K : ℝ} (hK : 1 ≤ K)
    (P : LeftLocal S.state.matrix D
      (fun v => asLocalPOVM (S.bobMeasurement v)) (leftDelta D S) K)
    (Q : RightLocal S.state.matrix D
      (fun v => asLocalPOVM (S.bobMeasurement v)) (rightDelta D S) K) :
    ∃ T : QuantumParallelRepetition.Strategy (asGame D hb),
      T.Alice = S.Alice ∧ T.Bob = S.Bob ∧ HEq T.state S.state ∧
      GameDilation.IsProjective T ∧
      1 - T.winProbability ≤ 52000 * K * (1 - S.winProbability) := by
  obtain ⟨E, H, hE, hH, h⟩ :=
    same_state_recovered S.state.positive D
      (fun e => asLocalPOVM (S.aliceMeasurement e)) (fun v => asLocalPOVM (S.bobMeasurement v))
      (leftDelta D S) (rightDelta D S) hK (rightDelta_nonnegative D S) P Q
      (newLoss_eq D hb hk S).le
  exact ⟨recoveredStrategy D hb S E H, rfl, rfl, HEq.rfl,
    recoveredStrategy_projective D hb S E H hE hH, (recoveredStrategy_loss D hb S E H).trans_le h⟩

end Papers.LowTotalDegree.BCSHalting.RecoveryScore
