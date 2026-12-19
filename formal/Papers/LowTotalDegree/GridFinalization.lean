module

public import Papers.LowTotalDegree.MixedFinalization
public import Papers.LowTotalDegree.GridDecode
import Mathlib.Tactic

/-! Grid appendix: original-space projective rounding from a decoded table
predictor. The finite question law is arbitrary and need not be a pair law. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Comparison FilterIteration MixedRounding
open Papers.LowTotalDegree.RectangularRounding
open Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder BigOperators

variable {a b e L J Z S : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype e] [Fintype L] [Fintype J] [Fintype S] [DecidableEq S]

theorem grid_avg_group_le_mixed (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (z : J → Z) (ev : L → Z → S) (X : e → Matrix a b ℂ)
    {P : L → Matrix a a ℂ} {Q : L → Matrix b b ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q) :
    (∑ j, w j * lossSum X (grp ev P (z j)) (grp ev Q (z j))) ≤ lossSum X P Q := by
  simp only [lossSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_le_sum fun i _ => avg_group_le w hw hw1 z ev (X i) hP hQ

omit [DecidableEq S] in
private theorem avg_chain_mixed (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (X : e → Matrix a b ℂ)
    {M P : J → S → Matrix a a ℂ} {N Q : J → S → Matrix b b ℂ}
    (hM : ∀ j, IsPOVM (M j)) (hP : ∀ j, IsPOVM (P j))
    (hN : ∀ j, IsPOVM (N j)) (hQ : ∀ j, IsPOVM (Q j)) :
    (∑ j, w j * lossSum X (M j) (Q j)) ≤
      3 * ((∑ j, w j * lossSum X (M j) (N j)) + (∑ j, w j * lossSum X (P j) (N j)) +
        (∑ j, w j * lossSum X (P j) (Q j))) := by
  have hswap (P : J → S → Matrix a a ℂ) (Q : J → S → Matrix b b ℂ) :
      ∑ j, w j * lossSum X (P j) (Q j) = ∑ i, ∑ j, w j * loss (X i) (P j) (Q j) := by
    simp only [lossSum, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hswap]
  calc _ ≤ ∑ i, 3 * ((∑ j, w j * loss (X i) (M j) (N j)) +
        (∑ j, w j * loss (X i) (P j) (N j)) + (∑ j, w j * loss (X i) (P j) (Q j))) :=
          sum_le_sum fun i _ => avg_chain w hw (X i) hM hP hN hQ
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Projective finalization on exactly the input spaces. This requires a
question-independent right predictor for the legal labels with evaluation cost
at most `r₀`, global separation on the point marginal, and a factor-two
local conversion of evaluation loss into whole-axis loss. -/
theorem original_space_finalize [Nonempty L]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (z : J → Z) (ev : L → Z → S)
    {A : J → S → Matrix a a ℂ} (hA : ∀ j, IsPOVM (A j))
    {B : Z → S → Matrix b b ℂ} (hB : ∀ x, IsPOVM (B x))
    (X : e → Matrix a b ℂ) (hX1 : (rightDensity X).trace = 1)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) {δ r₀ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ p q, p ≠ q → (1 : ℝ) / 2 ≤
      ∑ j, w j * (if ev p (z j) = ev q (z j) then 0 else 1))
    (hAB : (∑ j, w j * lossSum X (A j) (B (z j))) = δ)
    (hr : (∑ j, w j * lossSum X (A j) (grp ev Q (z j))) ≤ r₀)
    (wholeLoss : (L → Matrix b b ℂ) → ℝ)
    (hwhole : ∀ Q', IsPOVM Q' →
      wholeLoss Q' ≤ 2 * (∑ j, w j * lossSum X (A j) (grp ev Q' (z j)))) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      (∑ j, w j * lossSum X (grp ev P' (z j)) (B (z j))) ≤ 256 * (r₀ + δ) ∧
      lossSum X P' Q' ≤ 256 * (r₀ + δ) ∧ wholeLoss Q' ≤ 256 * (r₀ + δ) := by
  obtain ⟨P, hP, hv₀⟩ := MixedWordPGM.pgm_word_family w hw z hA ev X hQ hsep
  obtain ⟨P', Q', hP', hQ', hP'Q, hPQ', hP'Q'⟩ := round_original_mixed hP hQ X hX1
  have hP'p := ResidualBoost.projMeas_isPOVM hP'
  have hQ'p := ResidualBoost.projMeas_isPOVM hQ'
  let PP (j : J) := grp ev P' (z j)
  let PQ (j : J) := grp ev P (z j)
  let QQ (j : J) := grp ev Q (z j)
  let QP (j : J) := grp ev Q' (z j)
  have hl {M : L → Matrix a a ℂ} (hM : IsPOVM M) (j : J) : IsPOVM (grp ev M (z j)) :=
    Merge.group_isPOVM (fun x i => ev i x) hM (z j)
  have ht {M : L → Matrix b b ℂ} (hM : IsPOVM M) (j : J) : IsPOVM (grp ev M (z j)) :=
    Merge.group_isPOVM (fun x i => ev i x) hM (z j)
  let r := ∑ j, w j * lossSum X (A j) (QQ j)
  let v := lossSum X P Q
  have hv : v ≤ 4 * r := by
    rw [MixedWordPGM.familyEvalLoss_eq] at hv₀
    exact hv₀
  have hr0 : 0 ≤ r := sum_nonneg fun j _ => mul_nonneg (hw j) (lossSum_nonneg X (hA j) (ht hQ j))
  have hrR : r ≤ r₀ := hr
  have H1 : ∑ j, w j * lossSum X (PP j) (QQ j) ≤ 9 * v :=
    (grid_avg_group_le_mixed w hw hw1 z ev X hP'p hQ).trans hP'Q
  have H2 : ∑ j, w j * lossSum X (A j) (QQ j) = r := rfl
  have H4 : ∑ j, w j * lossSum X (PQ j) (QQ j) ≤ v :=
    grid_avg_group_le_mixed w hw hw1 z ev X hP hQ
  have H5 : ∑ j, w j * lossSum X (PQ j) (QP j) ≤ 9 * v :=
    (grid_avg_group_le_mixed w hw hw1 z ev X hP hQ'p).trans hPQ'
  have hc1 := avg_chain_mixed w hw X (hl hP'p) hA (ht hQ) (fun j => hB (z j))
  have hc2 := avg_chain_mixed w hw X hA (hl hP) (ht hQ) (ht hQ'p)
  have hv1 : ∑ j, w j * lossSum X (PP j) (B (z j)) ≤ 3 * (9 * v + r + δ) := by
    change (∑ j, w j * lossSum X (PP j) (B (z j))) ≤
      3 * ((∑ j, w j * lossSum X (PP j) (QQ j)) +
        (∑ j, w j * lossSum X (A j) (QQ j)) + (∑ j, w j * lossSum X (A j) (B (z j)))) at hc1
    linarith
  have hwBlock := hwhole Q' hQ'p
  have hv3 : wholeLoss Q' ≤ 2 * (3 * (r + 10 * v)) := by
    refine hwBlock.trans ?_
    change (∑ j, w j * lossSum X (A j) (QP j)) ≤
      3 * ((∑ j, w j * lossSum X (A j) (QQ j)) +
        (∑ j, w j * lossSum X (PQ j) (QQ j)) + (∑ j, w j * lossSum X (PQ j) (QP j))) at hc2
    linarith
  have hP'Q'' : lossSum X P' Q' ≤ 16 * v := hP'Q'
  refine ⟨P', Q', hP', hQ', ?_, ?_, ?_⟩
  · change (∑ j, w j * lossSum X (PP j) (B (z j))) ≤ _
    linarith
  · linarith
  · linarith

end Papers.LowTotalDegree.Grid
