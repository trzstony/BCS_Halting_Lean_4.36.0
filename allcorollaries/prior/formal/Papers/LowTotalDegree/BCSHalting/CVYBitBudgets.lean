module

public import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw
import Mathlib.Tactic

/-! Exact eight-branch weighting and numerical linear-error bookkeeping
for the CVY projective bit decoder. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Finset
open scoped BigOperators

structure CVYBranchCosts where
  ordinaryLine : ℝ
  pointedLine : ℝ
  ordinaryHidden : ℝ
  ordinaryDirect : ℝ
  pointedNonzeroHidden : ℝ
  pointedNonzeroDirect : ℝ
  pointedZeroHidden : ℝ
  pointedZeroDirect : ℝ

noncomputable def CVYBranchCosts.mean (B : CVYBranchCosts) : ℝ :=
  (B.ordinaryLine + B.pointedLine) / 4 + (B.ordinaryHidden + B.ordinaryDirect) / 8 +
    (B.pointedNonzeroHidden + B.pointedNonzeroDirect +
      B.pointedZeroHidden + B.pointedZeroDirect) / 16

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

noncomputable def cvyBranchCosts (f : BitDraw F k m s → ℝ) : CVYBranchCosts where
  ordinaryLine := 𝔼 l : LocalVerifierSampler.Line F m, cvyInnerAverage f (.inl l)
  pointedLine := 𝔼 i : Fin k, 𝔼 v : Point F m, cvyInnerAverage f (.inr (i, v))
  ordinaryHidden := 𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F, cvyHiddenAverage f (.inl l) t
  ordinaryDirect := 𝔼 l : LocalVerifierSampler.Line F m, 𝔼 t : F, cvyDirectAverage f (.inl l) t
  pointedNonzeroHidden :=
    𝔼 i : Fin k, 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F, cvyHiddenAverage f (.inr (i, v)) t.val
  pointedNonzeroDirect :=
    𝔼 i : Fin k, 𝔼 v : Point F m, 𝔼 t : NonzeroParameter F, cvyDirectAverage f (.inr (i, v)) t.val
  pointedZeroHidden := 𝔼 i : Fin k, 𝔼 v : Point F m, cvyHiddenAverage f (.inr (i, v)) 0
  pointedZeroDirect := 𝔼 i : Fin k, 𝔼 v : Point F m, cvyDirectAverage f (.inr (i, v)) 0

theorem cvyBranchCosts_mean (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    (f : BitDraw F k m s → ℝ) :
    (cvyBranchCosts f).mean = bitRealExpect (bitDrawLaw hk hm hs) f := by
  rw [bitRealExpect_drawLaw]
  simp only [CVYBranchCosts.mean, cvyBranchCosts, cvyProbeAverage, div_eq_mul_inv,
    ← expect_mul, expect_add_distrib]
  ring

/-- Every line branch costs at most four times the full loss, and every
direct/hidden comparison conditioned on its subtype costs at most sixteen. -/
theorem cvyBranchCosts_le (f : BitDraw F k m s → ℝ) (hf : ∀ draw, 0 ≤ f draw)
    (hk : 0 < k) (hm : 0 < m) (hs : 0 < s) :
    let B := cvyBranchCosts f
    let e := bitRealExpect (bitDrawLaw hk hm hs) f
    B.ordinaryLine ≤ 4 * e ∧ B.pointedLine ≤ 4 * e ∧
      B.ordinaryHidden ≤ 16 * e ∧ B.ordinaryDirect ≤ 16 * e ∧
      B.pointedNonzeroHidden ≤ 16 * e ∧ B.pointedNonzeroDirect ≤ 16 * e ∧
      B.pointedZeroHidden ≤ 16 * e ∧ B.pointedZeroDirect ≤ 16 * e := by
  have h1 : 0 ≤ (cvyBranchCosts f).ordinaryLine := by
    unfold cvyBranchCosts cvyInnerAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h2 : 0 ≤ (cvyBranchCosts f).pointedLine := by
    unfold cvyBranchCosts cvyInnerAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h3 : 0 ≤ (cvyBranchCosts f).ordinaryHidden := by
    unfold cvyBranchCosts cvyHiddenAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h4 : 0 ≤ (cvyBranchCosts f).ordinaryDirect := by
    unfold cvyBranchCosts cvyDirectAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h5 : 0 ≤ (cvyBranchCosts f).pointedNonzeroHidden := by
    unfold cvyBranchCosts cvyHiddenAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  have h6 : 0 ≤ (cvyBranchCosts f).pointedNonzeroDirect := by
    unfold cvyBranchCosts cvyDirectAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => hf _
  have h7 : 0 ≤ (cvyBranchCosts f).pointedZeroHidden := by
    unfold cvyBranchCosts cvyHiddenAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => hf _
  have h8 : 0 ≤ (cvyBranchCosts f).pointedZeroDirect := by
    unfold cvyBranchCosts cvyDirectAverage
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _
  dsimp only
  rw [← cvyBranchCosts_mean hk hm hs]
  unfold CVYBranchCosts.mean
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

def cvyProbeConstant (K : ℝ) : ℝ := 336 + 156 * K

theorem cvyProbe_budget {e K H P G D : ℝ} (hH : H ≤ 16 * e) (hD : D ≤ 16 * e)
    (hP : P ≤ 4 * K * e) (hG : G ≤ 4 * K * e) :
    3 * (G + 6 * (H + P + G) + D) ≤ cvyProbeConstant K * e := by
  unfold cvyProbeConstant
  linarith

/-- Final numerical bookkeeping after the ordinary outer decoder and
pointed restriction comparison. -/
theorem cvyCoarsening_budget {e K A G C : ℝ}
    (hA : A ≤ 6 * cvyProbeConstant K * (1 + 2 * K) * e)
    (hG : G ≤ K * cvyProbeConstant K * e) (hC : C ≤ cvyProbeConstant K * e) :
    3 * (G + A + C) ≤ (21 + 39 * K) * cvyProbeConstant K * e := by
  linarith

end Papers.LowTotalDegree.BCSHalting.CVY
