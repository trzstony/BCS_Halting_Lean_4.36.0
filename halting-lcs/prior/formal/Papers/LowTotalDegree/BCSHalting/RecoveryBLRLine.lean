module

public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRLocal
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRRowLoss
public import Papers.LowTotalDegree.BCSHalting.RecoveryBLRReadout

/-! A single concrete line measurement decoded from its actual local test. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryBLRLine

open LocalVerifierSampler RecoveryBLRIndex RecoveryBLRAnswer RecoveryScore
open RecoveryLineAdapter RecoveryLineConditioning RecoveryBLRReadout ThreeVariableVerifierCore
open scoped BigOperators ComplexOrder
noncomputable section

local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [CharP F 2] [Fintype X] [Fintype Y] {k n : ℕ}
  (D : AffineGameReuse.Data X Y k)
  {G : QuantumParallelRepetition.Game (Equation (Variable (F := F) D))
    (Variable (F := F) D) SampledComparisonGame.Answer Bool}

noncomputable def lineDelta (S : QuantumParallelRepetition.Strategy G) (l : Line F n)
    (tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → Variable (F := F) D) : ℝ :=
  𝔼 p : DistinctPair F, 𝔼 i : Fin 3,
    let e := equation l p tag
    reject D S e (e.1 i)

open Classical in
theorem line_decode (S : QuantumParallelRepetition.Strategy G)
    (l : Line F n) (tag : ((Fin n → F) × TraceIndex F) ⊕ TraceIndex F → Variable (F := F) D)
    (htag : Function.Injective tag) (hn : 2 < Fintype.card (Fin 2 → F)) :
    ∃ A : Cslib.Quantum.POVM (F × F) S.Alice,
      puncturedLoss S.state.matrix A
        (fun i => asLocalPOVM (S.bobMeasurement (tag (address l i)))) ≤
        sharpBlockConstant 3 * lineDelta D S l tag := by
  let B (i : Index F) := asLocalPOVM (S.bobMeasurement (tag (address l i)))
  let A (p : RecoveryPuncturedDesign.OrderedPair (Fin 2) F) :=
    asLocalPOVM (S.aliceMeasurement (equation l (pairEquiv F p) tag))
  obtain ⟨P, _, hPs, hP⟩ := ordered_decode_with_decEq hn S.state.positive S.state.trace_one A
    (fun x => StrategyMatrix.mapOutcome bit (B (indexEquiv F x)))
  refine ⟨StrategyMatrix.mapOutcome readPair P, ?_⟩
  rw [puncturedLoss_readPair S.state.positive P B hPs, Finset.sum_div]
  refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by unfold sharpBlockConstant; positivity))
  rw [← ordered_card_eq_with_decEq (F := F)]
  unfold lineDelta
  simp only [RecoveryMaskMarginals.expect_eq_inv_sum, Fintype.card_fin, Nat.cast_ofNat]
  rw [← Fintype.card_congr (pairEquiv F)]
  rw [div_eq_mul_inv, mul_comm _ (_⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (show
    0 ≤ (Fintype.card (RecoveryPuncturedDesign.OrderedPair (Fin 2) F) : ℝ)⁻¹ by positivity)
  let f (p : DistinctPair F) :=
    (3 : ℝ)⁻¹ * ∑ i : Fin 3, reject D S (equation l p tag) ((equation l p tag).1 i)
  have hsum : (∑ p, f (pairEquiv F p)) = ∑ p, f p :=
    Fintype.sum_equiv (pairEquiv F) _ _ (fun _ => rfl)
  change _ ≤ ∑ p, f p
  rw [← hsum]
  apply Finset.sum_le_sum
  intro p _
  simp only [f, div_eq_mul_inv]
  rw [mul_comm _ ((3 : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have he : (equation l (pairEquiv F p) tag).1 i =
      tag (address l (indexEquiv F (RecoveryPuncturedDesign.entry p i))) := by
    rw [entry_eq F]
    rfl
  dsimp only [A, B]
  rw [← he]
  let e := equation l (pairEquiv F p) tag
  have hi : Function.Injective e.1 := equation_injective l (pairEquiv F p) htag
  change MixedBlock.prob S.state.matrix (answerPOVM p (asLocalPOVM (S.aliceMeasurement e)))
    (StrategyMatrix.mapOutcome bit (asLocalPOVM (S.bobMeasurement (e.1 i))))
    (fun f b => f (RecoveryPuncturedDesign.entry p i) ≠ b) ≤ reject D S e (e.1 i)
  unfold answerPOVM
  rw [mixed_prob_mapOutcome S.state.positive, prob_eq_sum, reject, prob_eq_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : accept e (e.1 i) a b = true
  · have hh : parity3 a = false ∧ responseAtSlot a i = b := by
      simpa only [accept_slot_eq e hi i, decide_eq_true_eq, show e.2 = false from rfl] using h
    simp [h, word_at_entry, repairThreeAnswer_eq_of_legal hh.1, hh.2]
  · simp only [h, word_at_entry]
    split <;> first | exact le_rfl | exact S.outcomeProbability_nonneg _ _ _ _

end

end Papers.LowTotalDegree.BCSHalting.RecoveryBLRLine
