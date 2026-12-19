module

public import Papers.LowTotalDegree.MixedRounding
public import Papers.LowTotalDegree.MixedWordPGM
import Mathlib.Tactic

/-! The block-test finalization on the original factors of a finite mixed state. -/

@[expose] public section

namespace Papers.LowTotalDegree.MixedRounding

open Matrix Finset Comparison FilterIteration
open Papers.LowTotalDegree.RectangularRounding
open Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {a b e L J Z S G : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype e] [Fintype L] [Fintype J] [Fintype S] [DecidableEq S]

private lemma avg_group_le_mixed (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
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

variable [Fintype Z] [DecidableEq Z] [Fintype G]

/-- Projective finalization for a mixed state given one Bob predictor, with the pure-state
constant unchanged. -/
theorem finalize_mixed [Nonempty L] {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    {E : Finset Z → G → Matrix a a ℂ} (hE : ∀ T, IsPOVM (E T))
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hev : Function.Injective ev)
    (hglobal : ∀ T i j, μ T ≠ 0 → (∃ x ∈ T, ev i x ≠ ev j x) →
      ((T.filter fun z => ev i z = ev j z).card : ℝ) ≤ χ * ((T.card : ℝ) - 1))
    (hlegal : ∀ T g P x, μ T ≠ 0 → E T g ≠ 0 → x ∈ T → loc g x ≠ ev P x →
      ((T.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((T.card : ℝ) - 1))
    {B : Z → S → Matrix b b ℂ} (hB : ∀ z, IsPOVM (B z))
    (X : e → Matrix a b ℂ) (hX1 : (rightDensity X).trace = 1)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) {δ K₁ : ℝ} (hδ : 0 ≤ δ)
    (hAB : (∑ j : Finset Z × Z, queryWeight μ j *
      lossSum X (grp loc (E j.1) j.2) (B j.2)) = δ)
    (hr : (∑ j : Finset Z × Z, queryWeight μ j *
        lossSum X (grp loc (E j.1) j.2) (grp ev Q j.2)) ≤ K₁ * δ) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      (∑ j : Finset Z × Z, queryWeight μ j * lossSum X (grp ev P' j.2) (B j.2)) ≤
        256 * (1 + K₁) * δ ∧ lossSum X P' Q' ≤ 256 * (1 + K₁) * δ ∧
      (∑ i, wholeBlockLoss μ E loc ev (X i) Q') ≤ 256 * (1 + K₁) * δ := by
  let w := queryWeight μ
  let A : Finset Z × Z → S → Matrix a a ℂ := fun j => grp loc (E j.1) j.2
  have hA : ∀ j, IsPOVM (A j) := fun j => Merge.group_isPOVM (fun x g => loc g x) (hE j.1) j.2
  have hw := query_nonneg hμ
  have hw1 := query_sum hμ
  obtain ⟨P, hP, hv₀⟩ := MixedWordPGM.pgm_word_family w hw Prod.snd hA ev X hQ
    (BlockRounding.eval_separated hμ ev hev hχ0 hχ hglobal)
  obtain ⟨P', Q', hP', hQ', hP'Q, hPQ', hP'Q'⟩ := round_original_mixed hP hQ X hX1
  have hP'p := ResidualBoost.projMeas_isPOVM hP'
  have hQ'p := ResidualBoost.projMeas_isPOVM hQ'
  let PP : Finset Z × Z → S → Matrix a a ℂ := fun j => grp ev P' j.2
  let PQ : Finset Z × Z → S → Matrix a a ℂ := fun j => grp ev P j.2
  let QQ : Finset Z × Z → S → Matrix b b ℂ := fun j => grp ev Q j.2
  let QP : Finset Z × Z → S → Matrix b b ℂ := fun j => grp ev Q' j.2
  have hl {M : L → Matrix a a ℂ} (hM : IsPOVM M) (j : Finset Z × Z) : IsPOVM (grp ev M j.2) :=
    Merge.group_isPOVM (fun x i => ev i x) hM j.2
  have ht {M : L → Matrix b b ℂ} (hM : IsPOVM M) (j : Finset Z × Z) : IsPOVM (grp ev M j.2) :=
    Merge.group_isPOVM (fun x i => ev i x) hM j.2
  let r := ∑ j, w j * lossSum X (A j) (QQ j)
  let v := lossSum X P Q
  have hv : v ≤ 4 * r := by
    rw [MixedWordPGM.familyEvalLoss_eq] at hv₀
    exact hv₀
  have hr0 : 0 ≤ r := sum_nonneg fun j _ => mul_nonneg (hw j) (lossSum_nonneg X (hA j) (ht hQ j))
  have H1 : ∑ j, w j * lossSum X (PP j) (QQ j) ≤ 9 * v :=
    (avg_group_le_mixed w hw hw1 Prod.snd ev X hP'p hQ).trans hP'Q
  have H2 : ∑ j, w j * lossSum X (A j) (QQ j) = r := rfl
  have H3 : ∑ j, w j * lossSum X (A j) (B j.2) = δ := hAB
  have H4 : ∑ j, w j * lossSum X (PQ j) (QQ j) ≤ v :=
    avg_group_le_mixed w hw hw1 Prod.snd ev X hP hQ
  have H5 : ∑ j, w j * lossSum X (PQ j) (QP j) ≤ 9 * v :=
    (avg_group_le_mixed w hw hw1 Prod.snd ev X hP hQ'p).trans hPQ'
  have hc1 := avg_chain_mixed w hw X (hl hP'p) hA (ht hQ) (fun j => hB j.2)
  have hc2 := avg_chain_mixed w hw X hA (hl hP) (ht hQ) (ht hQ'p)
  have hv1 : ∑ j, w j * lossSum X (PP j) (B j.2) ≤ 3 * (9 * v + r + δ) := by
    change (∑ j, w j * lossSum X (PP j) (B j.2)) ≤
      3 * ((∑ j, w j * lossSum X (PP j) (QQ j)) +
        (∑ j, w j * lossSum X (A j) (QQ j)) + (∑ j, w j * lossSum X (A j) (B j.2))) at hc1
    linarith
  have hwBlock : (∑ i, wholeBlockLoss μ E loc ev (X i) Q') ≤
      2 * (∑ j, w j * lossSum X (A j) (QP j)) := by
    calc _ ≤ ∑ i, 2 * ∑ j, w j * loss (X i) (A j) (QP j) :=
          sum_le_sum fun i _ => whole_block_le hμ hE loc ev hχ hlegal (X i) hQ'p
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [lossSum, Finset.mul_sum]
  have hv3 : (∑ i, wholeBlockLoss μ E loc ev (X i) Q') ≤ 2 * (3 * (r + 10 * v)) := by
    refine hwBlock.trans ?_
    change (∑ j, w j * lossSum X (A j) (QP j)) ≤
      3 * ((∑ j, w j * lossSum X (A j) (QQ j)) +
        (∑ j, w j * lossSum X (PQ j) (QQ j)) + (∑ j, w j * lossSum X (PQ j) (QP j))) at hc2
    linarith
  exact ⟨P', Q', hP', hQ', Tensor.block_constants hδ hr0 hr hv hv1 hP'Q' hv3⟩

end Papers.LowTotalDegree.MixedRounding
