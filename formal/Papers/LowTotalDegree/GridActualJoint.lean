module

public import Papers.LowTotalDegree.GridOrderedDeviation
public import Papers.LowTotalDegree.GridRankOneVariation
import Mathlib.Tactic

/-! The complete joint-slot error estimate on the real rank-one ensemble. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {N H Q A I : Type} [Fintype N] [Fintype H] [Fintype Q] [Fintype A] [Fintype I]

open scoped Classical in
theorem grid_actual_pair_remainder [Nonempty Q] [Nonempty A]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1) (f g : Q × Q → H → A)
    (u : I → N → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, vectorSquare (u i) = 1)
    (table : I → Q → A)
    (hmode : ∀ i q a, realForm (M q a) (u i) (u i) ≤ realForm (M q (table i q)) (u i) (u i))
    (hbase : ∀ (i : I), (𝔼 q : Q, (1 - realForm (M q (table i q)) (u i) (u i))) ≤ 1 / 8)
    (U : I → Matrix N Unit ℂ)
    (hUgram : ∀ i, U i * (U i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i)))
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hcap : (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {m α ε θ : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hsmall : 64 * m * α ≤ 1)
    (hθ : θ ≤ 2 * √ε)
    (hθlift : meanHS (fun (t : HiddenPair Q) a =>
      localDilationError (V t.2) (symbolProjector (hiddenLabel f g t) a) (M (hiddenTested t) a) * X)
      ≤ θ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    (blockDefect p M X ≤ 2 * ε) →
    (∀ {L : Type} [Fintype L] (W : L → Matrix N N ℂ),
      (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i => disagreeMask (f t) (V t * W i * (V t)ᴴ) -
        disagreeMask (g t) (V t * W i * (V t)ᴴ)) ≤
          √(2 * m * α * (∑ i, blockDefect p M (W i))) + 20 * √ε) →
    let μ (t : Q × Q) (i : I) j := Complex.normSq ((V t *ᵥ u i) j)
    let q (t : HiddenPair Q × I) :=
      fineError (μ t.1.2 t.2) (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
    let sp := ∑ t, hiddenColumnWeight p w t * q t
    let s := ∑ i, w i * ∑ q, p q * (1 - realForm (M q (table i q)) (u i) (u i))
    let J := ∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, if
      f t.1.2 j ≠ table t.2 t.1.2.1 ∧ g t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
    √sp ≤ √s + 4 * √ε ∧ sp - J ≤ 11 * s / 16 + 20 * √(s * ε) + 424 * ε := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let μ (t : Q × Q) (i : I) j := Complex.normSq ((V t *ᵥ u i) j)
  let q (t : HiddenPair Q × I) :=
    fineError (μ t.1.2 t.2) (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
  let sp := ∑ t, hiddenColumnWeight p w t * q t
  let B (i : I) (x : Q) a := realForm (M x a) (u i) (u i)
  let s := ∑ i, w i * ∑ q, p q * (1 - B i q (table i q))
  dsimp only
  intro he hvar
  have hp (x : Q) : 0 ≤ p x := by positivity
  have hp₁ : ∑ x, p x = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hpμ (t : Q × Q) (i : I) := grid_fine_distribution (V t) (hV t) (u i) (hu i)
  have hB (i : I) (q : Q) := unit_povm_distribution (M q) (hM q) (u i) (hu i)
  have hBase (i : I) : ∑ q, p q * (1 - B i q (table i q)) ≤ 1 / 8 := by
    rw [← grid_uniform_expect_sum]
    exact hbase i
  have hdom : (X * X - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef := by
    simpa only [hUgram] using hcap
  obtain ⟨lam, hnlam, hdev, hcost⟩ :=
    grid_ordered_probability_deviation V hV f g M u w hw hu hX hdom hθlift
  have hj := grid_ordered_joint_remainder p hp hp₁ w hw table μ
    (fun t i j => (hpμ t i).1 j) (fun t i => (hpμ t i).2) f g B
    (fun i q a => ((hB i q).1 a).1) (fun i q => (hB i q).2)
    hmode hBase lam hnlam hdev hcost
  have hw' (t : HiddenPair Q × I) : 0 ≤ hiddenColumnWeight p w t :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp t.1.2.1) (hp t.1.2.2))) (hw _)
  have hs : 0 ≤ s :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun q _ =>
      mul_nonneg (hp q) (sub_nonneg.mpr ((hB i q).1 _).2))
  have hsp : 0 ≤ sp := sum_nonneg fun t _ => mul_nonneg (hw' t)
    (grid_fineError_bounds _ (hpμ _ _).1 (hpμ _ _).2 _ _).1
  have hL := grid_rank_one_exclusive_bound p hp hp₁ M hM V f g u hu table w hw hdom hm hα hε
    hsmall hvar
  have hLeq :
      (∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, ∑ k, if
        (f t.1.2 j = f t.1.2 k) ≠ (g t.1.2 j = g t.1.2 k) then
        μ t.1.2 t.2 j * μ t.1.2 t.2 k else 0) =
      𝔼 t : Q × Q, ∑ i, w i * ∑ j, ∑ k, if
        (f t j = f t k) ≠ (g t j = g t k) then μ t i j * μ t i k else 0 := by
    have hb := grid_uniform_hidden_weights w (fun (t : HiddenPair Q) i =>
      ∑ j, ∑ k, if (f t.2 j = f t.2 k) ≠ (g t.2 j = g t.2 k) then μ t.2 i j * μ t.2 i k else 0)
    dsimp only at hb
    rw [hb]
    simp [Fintype.expect_prod_type]
  dsimp only at hj
  rw [hLeq] at hj
  have habs := grid_ordered_error_mass_stability V hV f g M hM table u w hu U hUgram hX hcap hθlift
  have he' : √(blockDefect p M X) ≤ 2 * √ε := by
    have hb : blockDefect p M X ≤ 4 * ε := by linarith only [he, hε]
    refine (Real.sqrt_le_sqrt hb).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have habs' : |√sp - √s| ≤ θ + √(blockDefect p M X) := habs
  have hroot : √sp ≤ √s + 4 * √ε := by linarith only [(le_abs_self _).trans habs', hθ, he']
  exact ⟨hroot, one_slot_error hs hsp hε hroot hθ hL hj⟩

end Papers.LowTotalDegree.Grid
