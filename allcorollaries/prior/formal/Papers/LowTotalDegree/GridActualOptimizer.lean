module

public import Papers.LowTotalDegree.GridActualJoint
public import Papers.LowTotalDegree.GridFreshCombine
public import Papers.LowTotalDegree.GridCompletedTables
public import Papers.LowTotalDegree.BCSHalting.FreshWeightEstimate
public import Papers.LowTotalDegree.BCSHalting.NormalizedEnsemble
import Mathlib.Tactic

/-! The genuine finite table optimizer for the grid. It uses the actual
ordered-pair disagreement variation and the same-state fresh filter. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {N H Q A : Type} [Fintype N] [Fintype H] [Fintype Q] [Fintype A]
  [Nonempty Q] [Nonempty A]

set_option maxHeartbeats 450000 in
-- Assemble the finite optimizer and both quantitative steps.
open scoped Classical in
theorem grid_actual_optimized_tables
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1) (x z : Q × Q → H → A)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    {m α ε θ : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hsmall : 64 * m * α ≤ 1)
    (hθ : θ ≤ 2 * √ε)
    (hθlift : meanHS (fun (t : HiddenPair Q) a =>
      localDilationError (V t.2) (symbolProjector (hiddenLabel x z t) a) (M (hiddenTested t) a) * X)
      ≤ θ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    blockDefect p M X ≤ 2 * ε →
    (∀ {L : Type} [Fintype L] (W : L → Matrix N N ℂ),
      (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i => disagreeMask (x t) (V t * W i * (V t)ᴴ) -
        disagreeMask (z t) (V t * W i * (V t)ᴴ)) ≤
          √(2 * m * α * (∑ i, blockDefect p M (W i))) + 20 * √ε) →
    (∀ {B : Type} [Fintype B] (J : Matrix N B ℂ), Jᴴ * J = 1 →
      ∀ (T : Matrix B B ℂ), T.PosDef → (X * X - J * (T * T) * Jᴴ).PosSemidef →
        GridResidualM3 p (fun q a => Jᴴ * M q a * J) T ε) →
    ∃ T : (Q → A) → Matrix N N ℂ, Ensemble (X * X) T ∧
      (∑ f, (abstainingCosts p M (some f) * T f).trace.re) ≤ (2 : ℝ) ^ 130 * ε := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let e := blockDefect p M X
  let K q a := CFC.sqrt (M q a)
  dsimp only
  intro he hvar hMrs
  have hp : ∀ q, 0 ≤ p q := fun _ => by positivity
  have hp' : ∀ q, 0 < p q := fun _ => by positivity
  have hp₁ : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨W, hW, hmin⟩ := ensemble_minimizer (X * X) hρ (abstainingCosts p M) none
  let Z (f : Q → A) := CFC.sqrt (W (some f))
  have hZ (f : Q → A) : (Z f).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hZW (f : Q → A) : Z f * Z f = W (some f) := CFC.sqrt_mul_sqrt_self _ (hW.1 _).nonneg
  let I := NonzeroTableColumn Z
  let D (i : I) : Matrix N Unit ℂ := fun n _ => matrixColumn (Z i.1.1) i.1.2 n
  let table (i : I) : Q → A := i.1.1
  let w (i : I) := vectorSquare (matrixColumn (Z i.1.1) i.1.2)
  obtain ⟨u, hu, hmode, ht, hout, htotal, hdom, hs⟩ :=
    optimal_normalized_table_columns (X * X) p M W hW hmin Z hZ hZW
  dsimp only at hu hmode ht hout htotal hdom hs
  have hgram (i : I) : D i * (D i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i)) := by
    rw [show vecMulVec (u i) (star (u i)) = columnOuter (u i) (u i) from rfl, hout i]
    ext n k
    change (∑ j : Unit, D i n j * star (D i k j)) = _
    simp [D, columnOuter, Matrix.vecMulVec_apply]
  have hd : (X * X - ∑ i, D i * (D i)ᴴ).PosSemidef := by
    simpa only [hgram, w, columnOuter] using hdom
  let s := ∑ f, (abstainingCosts p M (some f) * W (some f)).trace.re
  have hs' : (∑ i, w i * ∑ q, p q * (1 - realForm (M q (table i q)) (u i) (u i))) = s := by
    simpa only [w, table, mul_sub, sum_sub_distrib, ← sum_mul, hp₁, one_mul] using hs
  have hmode' (i : I) (q : Q) (a : A) :
      realForm (M q a) (u i) (u i) ≤ realForm (M q (table i q)) (u i) (u i) :=
    hmode i q (hp' q) a
  have hbase (i : I) : (𝔼 q : Q, (1 - realForm (M q (table i q)) (u i) (u i))) ≤ 1 / 8 := by
    rw [grid_uniform_expect_sum]
    change (∑ q, p q * (1 - realForm (M q (table i q)) (u i) (u i))) ≤ 1 / 8
    simp only [mul_sub, sum_sub_distrib, mul_one, hp₁]
    exact ht i
  obtain ⟨U, W', hU, hUcap, hW', hret⟩ := fresh_point_update p hp hp₁ M hM D hX hd table id
  have hret' (f : Q → A) : W' (some f) = ∑ q, (p q : ℂ) •
      ∑ i ∈ univ.filter (fun i => table i = f),
        (X * K q (table i q) * U i) * (X * K q (table i q) * U i)ᴴ := by
    refine (hret f).trans (sum_congr rfl fun q _ => congrArg ((p q : ℂ) • ·) ?_)
    refine sum_congr (by ext i; simp) (fun _ _ => rfl)
  let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
  have hJoint := grid_actual_pair_remainder M hM V hV x z u w (fun i => (hu i).1.le)
    (fun i => (hu i).2) table hmode' hbase D hgram hX.isHermitian hd hm hα hε hsmall
    hθ hθlift he hvar
  have hBoost := grid_fresh_pair_cost M hM V hV x z table U hUcap hX.isHermitian u w
    (fun i => by rw [hU]; exact hgram i) hθ hε hθlift W' he hret'
  let μ (q : Q × Q) (i : I) j := Complex.normSq ((V q *ᵥ u i) j)
  let qz (t : HiddenPair Q × I) :=
    fineError (μ t.1.2 t.2) (hiddenLabel x z t.1) (table t.2 (hiddenTested t.1))
  let sp := ∑ t, hiddenColumnWeight p w t * qz t
  let J := ∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, if
    x t.1.2 j ≠ table t.2 t.1.2.1 ∧ z t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
  have hJrem : √sp ≤ √s + 4 * √ε ∧
      sp - J ≤ 11 * s / 16 + 20 * √(s * ε) + 424 * ε := by
    rw [← hs']
    exact hJoint
  have hBrem : √s' ≤ √(sp - J) + 10 * √ε := hBoost
  have hs0 : 0 ≤ s := sum_nonneg fun f _ => Comparison.re_trace_mul_nonneg
    (abstaining_table_is_effect p hp hp₁ M hM f).1 (hW.1 _)
  have hs'0 : 0 ≤ s' := sum_nonneg fun f _ => Comparison.re_trace_mul_nonneg
    (abstaining_table_is_effect p hp hp₁ M hM f).1 (hW'.1 _)
  have hww (t : HiddenPair Q × I) : 0 ≤ hiddenColumnWeight p w t :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp t.1.2.1) (hp t.1.2.2))) (hu t.2).1.le
  have hJ0 : 0 ≤ J := sum_nonneg fun t _ => mul_nonneg (hww t)
    (sum_nonneg fun j _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl)
  have hrem : 0 ≤ sp - J := by
    unfold sp J
    rw [← sum_sub_distrib]
    refine sum_nonneg fun t _ => ?_
    rw [← mul_sub]
    refine mul_nonneg (hww t) ?_
    rw [sub_nonneg]
    obtain ⟨⟨b, t⟩, i⟩ := t
    unfold qz fineError
    simp only [hiddenLabel, hiddenTested]
    cases b <;>
      refine sum_le_sum fun j _ => ?_ <;>
      by_cases h1 : x t j = table i t.1 <;> by_cases h2 : z t j = table i t.2 <;>
      simp [h1, h2, μ, Complex.normSq_nonneg]
  have hb := boosting_error hs0 hs'0 hε hJ0 hrem hJrem.1 hJrem.2 hBrem
  let lost := ∑ q, p q * ∑ i, ∑ a, if a ≠ table i q then rectSquare (X * K q a * U i) else 0
  have hLost := grid_fresh_discarded_norm p hp hp₁ M hM table U hUcap hX.isHermitian
  let old := ∑ q, p q * ∑ i, ∑ a, if a ≠ table i q then rectSquare (K q a * X * U i) else 0
  have hOld : old = s := by
    have hc (q : Q) (a : A) (i : I) :
        rectSquare (K q a * X * U i) = w i * realForm (M q a) (u i) (u i) := by
      have h := grid_slot_baseline_column_probability (1 : Matrix N N ℂ)
        (by simp) ((hM q).1 a) (D i) (u i) (w i) (hgram i)
      simpa only [K, Matrix.one_mul, Matrix.mul_assoc, hU] using h
    have hd' (q : Q) (i : I) :
        (∑ a, if a ≠ table i q then w i * realForm (M q a) (u i) (u i) else 0) =
          w i * (1 - realForm (M q (table i q)) (u i) (u i)) := by
      have h := grid_fineError_complement (fun a => realForm (M q a) (u i) (u i))
        ((unit_povm_distribution (M q) (hM q) (u i) (hu i).2).2) id (table i q)
      unfold fineError at h
      simp only [id_eq, sum_ite_eq', mem_univ, ite_true] at h
      rw [← h, mul_sum]
      exact sum_congr rfl fun a _ => by by_cases ha : a ≠ table i q <;> simp [ha]
    simp only [old, hc, hd', mul_sum]
    rw [sum_comm, ← hs']
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have hLost' : √lost ≤ √old + √(2 * e) := hLost
  rw [hOld] at hLost'
  have hl0 : 0 ≤ lost := sum_nonneg fun t _ => mul_nonneg (hp t)
    (sum_nonneg fun i _ => sum_nonneg fun a _ => ite_nonneg
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1 le_rfl)
  have hls := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hLost'
  rw [Real.sq_sqrt hl0] at hls
  have hGram : (∑ i, (X * U i) * (X * U i)ᴴ) = X * X - W none := by
    simpa only [hU, hgram, w, columnOuter] using htotal
  have hdW := optimal_fresh_weight_change p hp hp₁ M hM hX U hUcap W W' hW hW' hmin
    hGram table hret'
  have hdW' : (W' none).trace.re - (W none).trace.re ≤ lost + 116 * √(s * e) := hdW
  exact grid_complete_optimized_tables p hp hp₁ M hM hX W W' hW hW' hmin hε hMrs he hb
    (hdW'.trans (add_le_add hls le_rfl))

end Papers.LowTotalDegree.Grid
