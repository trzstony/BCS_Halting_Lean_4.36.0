module

public import Papers.LowTotalDegree.ResidualVector
public import Papers.LowTotalDegree.FilterIteration
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

/-!
# The residual and the fixed-accuracy boost

The operator steps after the iterated filter in Section 5 of revised `tensor-stability.tex`.
For the retained part, normalization on the support is the same matrix formula as the PGM.
-/

@[expose] public section

namespace Papers.LowTotalDegree.ResidualBoost

open Matrix Finset Comparison PGM
open _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {L : Type*} [Fintype L] {S : Type*} [Fintype S] [DecidableEq S]
variable {Z J K : Type*} [Fintype J] [Fintype K]

set_option linter.unusedDecidableInType false in
private lemma sqrt_cfc {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc]

set_option linter.unusedDecidableInType false in
private lemma sqrt_mul_support_inverse {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * cfc fR M = cfc fP M := by
  rw [sqrt_cfc hM, cfc_mul']
  refine cfc_eqOn hM fun t ht => ?_
  unfold fR fP
  split_ifs with h0
  · simp
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h0))).ne'

set_option linter.unusedDecidableInType false in
private lemma sqrt_mul_kernel {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * (1 - cfc fP M) = 0 := by
  rw [sqrt_cfc hM, Matrix.mul_sub, Matrix.mul_one, cfc_mul', sub_eq_zero]
  refine cfc_eqOn hM fun t _ => ?_
  by_cases h0 : t = 0 <;> simp [fP, h0]

set_option linter.unusedDecidableInType false in
private lemma pgm_sandwich {σ : L → Matrix n n ℂ} (hσ : ∀ P, (σ P).PosSemidef)
    (c : L → ℝ) (P : L) :
    let Y := CFC.sqrt (∑ Q, σ Q)
    Y * pgm σ c P * Y = σ P := by
  let M := ∑ P, σ P
  let Y := CFC.sqrt M
  let U := cfc fR M
  let E := cfc fP M
  have hM : M.PosSemidef := omega_psd hσ
  have hYU : Y * U = E := sqrt_mul_support_inverse hM
  have hUY : U * Y = E := by
    have h := congrArg conjTranspose hYU
    rw [conjTranspose_mul, Merge.sqrt_herm, (cfc_herm _ _).eq, (cfc_herm _ _).eq] at h
    exact h
  have hK : Y * (1 - E) = 0 := sqrt_mul_kernel hM
  change Y * (U * σ P * U + (c P : ℂ) • (1 - E)) * Y = σ P
  rw [Matrix.mul_add, Matrix.mul_smul, hK, smul_zero, add_zero,
    show Y * (U * σ P * U) * Y = (Y * U) * σ P * (U * Y) by simp only [Matrix.mul_assoc],
    hYU, hUY]
  exact congrArg (· * E) (supp_sigma hσ P) |>.trans (sigma_supp hσ P)

/-- The retained coefficient matrix has a complete predictor realizing the original retained
ensemble, including when that matrix is singular. -/
theorem exists_retained_predictor [Nonempty L] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) :
    ∃ G : L → Matrix n n ℂ, IsPOVM G ∧ ∀ P, retained X F * G P * retained X F = X * F P * X := by
  classical
  let σ := fun P => X * F P * X
  have hσ : ∀ P, (σ P).PosSemidef := fun P => by
    simpa only [σ, hX.eq] using (hF.1 P).mul_mul_conjTranspose_same X
  let P₀ : L := Classical.choice inferInstance
  let c : L → ℝ := fun P => if P = P₀ then 1 else 0
  have hc : ∀ P, 0 ≤ c P := fun P => by
    simp only [c]
    split <;> norm_num
  have hc1 : ∑ P, c P = 1 := by simp [c]
  exact ⟨pgm σ c, pgm_isPOVM hσ hc hc1, pgm_sandwich hσ c⟩

omit [Fintype S] [DecidableEq S] in
/-- On the retained vector that predictor has precisely the retained error of the filter. -/
theorem retained_error [Nonempty L] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {F : L → Matrix n n ℂ} (hF : IsSub F) (w : J → ℝ) (z : J → Z)
    (A : J → S → Matrix n n ℂ) (ev : L → Z → S) :
    ∃ G : L → Matrix n n ℂ, IsPOVM G ∧ eX w z A ev (retained X F) G = eX w z A ev X F := by
  obtain ⟨G, hG, h⟩ := exists_retained_predictor hX hF
  refine ⟨G, hG, ?_⟩
  simp only [eX, Matrix.mul_assoc (1 - A _ _), h]

/-- The trace definitions of complete-predictor error in the filter and merge agree. -/
theorem complete_error_eq (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ)
    (ev : L → Z → S) (X : Matrix n n ℂ) {F : L → Matrix n n ℂ} (hF : IsPOVM F) :
    eX w z A ev X F = Merge.eV w A (fun j P => ev P (z j)) X F := by
  unfold eX Merge.eV dsq
  refine sum_congr rfl fun j _ => congrArg (w j * ·) ?_
  simp only [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
  congr 1
  · rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hF.2, Matrix.mul_one]
  · rw [sum_eval ev (z j) (fun a P => (A j a * X * F P * X).trace.re)]
    exact sum_congr rfl fun a _ => by
      simp only [Merge.group, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]


open _root_.Papers.LowTotalDegree.Dilation
open FilterIteration (Coupling)

omit [DecidableEq S] in
/-- A projective measurement is a complete POVM. -/
theorem projMeas_isPOVM {E : S → Matrix n n ℂ} (hE : IsProjMeas E) : IsPOVM E := by
  refine ⟨fun a => ?_, hE.2⟩
  simpa only [(hE.1 a).1, (hE.1 a).2] using posSemidef_conjTranspose_mul_self (E a)

omit [DecidableEq S] in
private theorem projective_difference {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {M N : S → Matrix n n ℂ} (hM : IsProjMeas M) (hN : IsProjMeas N) :
    (∑ a, ‖hs (M a * X - X * N a)‖ ^ 2) = 2 * dsq X M N := by
  have hsum (E : S → Matrix n n ℂ) (hE : ∑ a, E a = 1) :
      ∑ a, (E a * X * X).trace.re = (X * X).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, hE,
      Matrix.one_mul]
  have ht (a : S) : ‖hs (M a * X - X * N a)‖ ^ 2 =
      (M a * X * X).trace.re + (N a * X * X).trace.re - 2 * (M a * X * N a * X).trace.re := by
    rw [hs_norm_sq]
    simp only [conjTranspose_sub, conjTranspose_mul, hX.eq, (hM.1 a).1, (hN.1 a).1,
      Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hMM : (X * M a * (M a * X)).trace = (M a * X * X).trace := by
      rw [Matrix.mul_assoc X, ← Matrix.mul_assoc (M a), (hM.1 a).2, trace_mul_comm X]
    have hNN : (N a * X * (X * N a)).trace = (N a * X * X).trace := by
      rw [show N a * X * (X * N a) = (N a * X * X) * N a by simp only [Matrix.mul_assoc],
        trace_mul_comm (N a * X * X), ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hN.1 a).2]
    have hMN : (X * M a * (X * N a)).trace = (M a * X * N a * X).trace := by
      rw [show X * M a * (X * N a) = X * (M a * X * N a) by simp only [Matrix.mul_assoc],
        trace_mul_comm X]
    have hNM : (N a * X * (M a * X)).trace = (M a * X * N a * X).trace := by
      rw [trace_mul_comm (N a * X)]
      simp only [Matrix.mul_assoc]
    rw [hMM, hNN, hMN, hNM]
    ring
  simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsum M hM.2, hsum N hN.2, dsq]
  ring

omit [DecidableEq S] in
/-- Equation `eq:AB` represents twice the measurement disagreement. -/
theorem dAB_eq_double_loss (w : J → ℝ) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z))
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    dAB w z A B X = 2 * ∑ j, w j * dsq X (A j) (B (z j)) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [projective_difference hX (hA j) (hB (z j))]
  ring

/-- The coupled strategy fixes Alice's question and draws a second block through that point. -/
noncomputable def freshLoss {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) (X : Matrix n n ℂ) : ℝ :=
  ∑ k, c.mass k * dsq X (A (c.old k)) (A (c.common k))

omit [DecidableEq S] in
/-- The fresh-block loss is nonnegative on positive coefficient matrices. -/
theorem fresh_nonneg {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j))
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : 0 ≤ freshLoss c A X :=
  sum_nonneg fun k _ => mul_nonneg (c.nonneg k) (dsq_nonneg hX (hA _) (hA _))

omit [DecidableEq S] in
private theorem dsq_chain_le {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {M N H : S → Matrix n n ℂ} (hM : IsPOVM M) (hN : IsPOVM N) (hH : IsPOVM H) :
    dsq X M H ≤ 2 * dsq X M N + 2 * dsq X N H := by
  have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gram_lemma_triangle hX hM hN hH) 2
  rw [Real.sq_sqrt (dsq_nonneg hX hM hH)] at hle
  nlinarith [Real.sq_sqrt (dsq_nonneg hX hM hN), Real.sq_sqrt (dsq_nonneg hX hN hH),
    sq_nonneg (√(dsq X M N) - √(dsq X N H))]

omit [DecidableEq S] in
/-- The fresh strategy is bounded by four times the loss through any shared prediction. -/
theorem fresh_le_through {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A N : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (hN : ∀ j, IsPOVM (N j))
    (heq : ∀ k, N (c.old k) = N (c.common k)) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    freshLoss c A X ≤ 4 * ∑ j, w j * dsq X (A j) (N j) := by
  let f := fun j => dsq X (A j) (N j)
  have hle k : dsq X (A (c.old k)) (A (c.common k)) ≤ 2 * f (c.old k) + 2 * f (c.common k) := by
    have h := dsq_chain_le hX (hA (c.old k)) (hN (c.old k)) (hA (c.common k))
    rw [heq k, dsq_comm X (N (c.common k))] at h
    change _ ≤ 2 * dsq X (A (c.old k)) (N (c.old k)) +
      2 * dsq X (A (c.common k)) (N (c.common k))
    rw [heq k]
    exact h
  calc freshLoss c A X ≤ ∑ k, c.mass k * (2 * f (c.old k) + 2 * f (c.common k)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle k) (c.nonneg k)
    _ = 4 * ∑ j, w j * dsq X (A j) (N j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (c.mass _) 2, ← Finset.mul_sum]
        rw [c.oldLaw f, c.commonLaw f]
        change 2 * (∑ j, w j * dsq X (A j) (N j)) + 2 * (∑ j, w j * dsq X (A j) (N j)) = _
        ring

/-- The off-diagonal matrix blocks whose squared Hilbert–Schmidt norm gives fresh loss. -/
noncomputable def freshVec {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) (X : Matrix n n ℂ) :
    EuclideanSpace ℂ ((K × S × S) × n × n) :=
  vecList fun i : K × S × S => ((√(c.mass i.1) : ℝ) : ℂ) •
    (if i.2.1 = i.2.2 then 0 else Merge.blk (A (c.old i.1)) (A (c.common i.1)) X i.2.1 i.2.2)

private theorem fresh_eq_norm {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : freshLoss c A X = ‖freshVec c A X‖ ^ 2 := by
  rw [freshVec, norm_vecList_weighted (fun i : K × S × S => c.mass i.1) (fun i => c.nonneg i.1),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  change c.mass k * dsq X (A (c.old k)) (A (c.common k)) =
    ∑ y : S × S, c.mass k * ‖hs (if y.1 = y.2 then 0 else
      Merge.blk (A (c.old k)) (A (c.common k)) X y.1 y.2)‖ ^ 2
  rw [← Finset.mul_sum]
  refine congrArg (c.mass k * ·) ?_
  rw [Merge.dsq_eq_offDiag (hA (c.old k)) (hA (c.common k)) hX, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h, hs_norm_sq]
  · simp only [h, ite_false, hs_norm_sq]

omit [Fintype S] in
private theorem freshVec_sub {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    freshVec c A (X - Y) = freshVec c A X - freshVec c A Y := by
  have h k a b : (if a = b then 0 else Merge.blk (A (c.old k)) (A (c.common k)) (X - Y) a b) =
      (if a = b then 0 else Merge.blk (A (c.old k)) (A (c.common k)) X a b) -
      (if a = b then 0 else Merge.blk (A (c.old k)) (A (c.common k)) Y a b) := by
    by_cases hab : a = b <;> simp [hab, Merge.blk, Matrix.mul_sub, Matrix.sub_mul]
  simp only [freshVec, h, smul_sub]
  rfl

omit [DecidableEq S] in
/-- The square root of the residual's fresh-block loss is bounded by the sum of the square
roots of the corresponding losses on the original and retained vectors. -/
theorem fresh_sub_sqrt_le {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    √(freshLoss c A (X - Y)) ≤ √(freshLoss c A X) + √(freshLoss c A Y) := by
  classical
  rw [fresh_eq_norm c hA (hX.sub hY), fresh_eq_norm c hA hX, fresh_eq_norm c hA hY,
    freshVec_sub]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using norm_sub_le (freshVec c A X) (freshVec c A Y)

omit [DecidableEq S] in
/-- **Equation `eq:res`.** On the true residual coefficient matrix, the fresh-block test
has unnormalized loss at most `8(δ+s)`, with `s` the actual retained filter error. -/
theorem fresh_residual_le {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) {F : L → Matrix n n ℂ} (hF : IsSub F)
    {G : L → Matrix n n ℂ} (hG : IsPOVM G)
    (heq : eX w z A ev (retained X F) G = eX w z A ev X F) {δ : ℝ}
    (hAB : dAB w z A B X = 2 * δ) :
    freshLoss c A (X - retained X F) ≤ 8 * (δ + eX w z A ev X F) := by
  classical
  let Y := retained X F
  let s := eX w z A ev X F
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hA' := fun j => projMeas_isPOVM (hA j)
  have hXloss := fresh_le_through c hA' (fun j => projMeas_isPOVM (hB (z j)))
    (fun k => congrArg B (c.samePoint k)) hX
  rw [dAB_eq_double_loss w z hA hB hX.isHermitian] at hAB
  have hXloss' : freshLoss c A X ≤ 4 * δ := by linarith
  have hδ : 0 ≤ δ := by linarith [fresh_nonneg c hA' hX]
  let N := fun j => Merge.group (fun j P => ev P (z j)) G j
  have hn : ∀ j, IsPOVM (N j) := fun j => Merge.group_isPOVM _ hG j
  have hb : ∀ k, N (c.old k) = N (c.common k) := fun k =>
    congrArg (grp ev G) (c.samePoint k)
  have hYloss := fresh_le_through c hA' hn hb hY
  change freshLoss c A Y ≤ 4 * Merge.eV w A (fun j P => ev P (z j)) Y G at hYloss
  rw [← complete_error_eq w z A ev Y hG, heq] at hYloss
  have hs : 0 ≤ s := by linarith [fresh_nonneg c hA' hY]
  have hD := (residual_pos_and_norm_le hX hF).1
  have h := fresh_sub_sqrt_le c hA' hX.isHermitian hY.isHermitian
  have h' : √(freshLoss c A (X - Y)) ≤ 2 * √δ + 2 * √s := by
    refine h.trans ?_
    exact add_le_add (by simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 from by norm_num] using Real.sqrt_le_sqrt hXloss')
      (by simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 from by norm_num] using Real.sqrt_le_sqrt hYloss)
  have hbnd := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rw [Real.sq_sqrt (fresh_nonneg c hA' hD)] at hbnd
  exact hbnd.trans (Tensor.residual_le hδ hs)


omit [DecidableEq n] in
private lemma trace_two_smul (t : ℝ) (X M N : Matrix n n ℂ) :
    (M * ((t : ℂ) • X) * N * ((t : ℂ) • X)).trace.re = t ^ 2 * (M * X * N * X).trace.re := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, pow_two]

omit [DecidableEq n] in
private lemma trace_square_smul (t : ℝ) (X : Matrix n n ℂ) :
    (((t : ℂ) • X) * ((t : ℂ) • X)).trace.re = t ^ 2 * (X * X).trace.re := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, pow_two]

omit [DecidableEq n] [DecidableEq S] in
/-- A real scaling of the coefficient matrix scales the fresh loss quadratically. -/
theorem fresh_smul {w : J → ℝ} {z : J → Z} (c : Coupling w z K)
    (A : J → S → Matrix n n ℂ) (X : Matrix n n ℂ) (t : ℝ) :
    freshLoss c A ((t : ℂ) • X) = t ^ 2 * freshLoss c A X := by
  simp only [freshLoss, dsq, trace_two_smul, trace_square_smul, ← Finset.mul_sum, ← mul_sub]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq S] [Fintype S] in
/-- A real scaling of the coefficient matrix scales the prediction error quadratically. -/
theorem eval_smul (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ) (ev : L → Z → S)
    (X : Matrix n n ℂ) (F : L → Matrix n n ℂ) (t : ℝ) :
    eX w z A ev ((t : ℂ) • X) F = t ^ 2 * eX w z A ev X F := by
  simp only [eX, trace_two_smul, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq S] in
/-- Any complete predictor has nonnegative evaluation error. -/
theorem eval_nonneg (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) {F : L → Matrix n n ℂ} (hF : IsPOVM F) :
    0 ≤ eX w z A ev X F := by
  classical
  rw [complete_error_eq w z A ev X hF]
  exact sum_nonneg fun j _ => mul_nonneg (hw j) (dsq_nonneg hX (hA j) (Merge.group_isPOVM _ hF j))

omit [DecidableEq S] in
/-- On an unnormalized state the prediction error is at most the squared norm of that state. -/
theorem eval_le_mass (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) {F : L → Matrix n n ℂ} (hF : IsPOVM F) :
    eX w z A ev X F ≤ (X * X).trace.re := by
  classical
  rw [complete_error_eq w z A ev X hF, Merge.eV]
  calc _ ≤ ∑ j, w j * (X * X).trace.re := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
        rw [dsq, sub_le_self_iff]
        refine sum_nonneg fun a _ => ?_
        have hP := (Merge.group_isPOVM (fun j P => ev P (z j)) hF j).1 a
        have hh := re_trace_mul_nonneg ((hA j).1 a) (hP.mul_mul_conjTranspose_same X)
        simpa only [hX.isHermitian.eq, Matrix.mul_assoc] using hh
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

omit [Fintype n] in
private theorem some_povm [Nonempty L] : ∃ F : L → Matrix n n ℂ, IsPOVM F := by
  classical
  let P₀ : L := Classical.choice inferInstance
  refine ⟨fun P => if P = P₀ then 1 else 0, fun P => ?_, by simp⟩
  by_cases h : P = P₀ <;> simp [h, PosSemidef.one, PosSemidef.zero]

omit [DecidableEq S] in
/-- Apply the fixed-accuracy decoder on a normalized residual when its loss is low enough.
Otherwise any complete measurement suffices for the stated unnormalized bound. -/
theorem fixed_accuracy_residual [Nonempty L] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) {z : J → Z} (c : Coupling w z K)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    {θ ξ : ℝ} (hθ : 0 ≤ θ) (hξ : 0 < ξ)
    (decode : ∀ V : Matrix n n ℂ, V.PosSemidef → (V * V).trace.re = 1 → freshLoss c A V ≤ ξ →
      ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX w z A ev V F ≤ θ)
    {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧
      eX w z A ev D F ≤ θ * (D * D).trace.re + freshLoss c A D / ξ := by
  classical
  let m := (D * D).trace.re
  have hm : 0 ≤ m := (Complex.nonneg_iff.mp
    (by simpa only [hD.isHermitian.eq] using (posSemidef_conjTranspose_mul_self D).trace_nonneg)).1
  have hδ := fresh_nonneg c hA hD
  by_cases h : 0 < m ∧ freshLoss c A D ≤ ξ * m
  · let t := (√m)⁻¹
    have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr h.1)
    have hts : t ^ 2 = m⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hm]
    let V := (t : ℂ) • D
    have hV : V.PosSemidef := hD.smul (Complex.zero_le_real.mpr ht.le)
    have hnorm : (V * V).trace.re = 1 := by
      rw [show V = (t : ℂ) • D by rfl, trace_square_smul, hts, inv_mul_cancel₀ h.1.ne']
    have hloss : freshLoss c A V ≤ ξ := by
      rw [show V = (t : ℂ) • D by rfl, fresh_smul, hts]
      exact (inv_mul_le_iff₀ h.1).mpr (by simpa only [mul_comm m ξ] using h.2)
    obtain ⟨F, hF, herr⟩ := decode V hV hnorm hloss
    change eX w z A ev ((t : ℂ) • D) F ≤ θ at herr
    rw [eval_smul, hts] at herr
    exact ⟨F, hF, ((inv_mul_le_iff₀ h.1).mp herr).trans
      (by linarith [div_nonneg hδ hξ.le])⟩
  · obtain ⟨F, hF⟩ := some_povm (n := n) (L := L)
    refine ⟨F, hF, Tensor.eD_le hθ hξ hm hδ ?_ (eval_le_mass w hw hw1 z hA ev hD hF)⟩
    exact fun hm' hloss => (h ⟨hm', hloss⟩).elim

omit [DecidableEq S] in
/-- Two-vector version of Lemma 5.2 with the sum of the two coefficient matrices. -/
theorem merge_pair [Nonempty L] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    {Y D : Matrix n n ℂ} (hY : Y.PosSemidef) (hD : D.PosSemidef)
    {G H : L → Matrix n n ℂ} (hG : IsPOVM G) (hH : IsPOVM H) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧
      eX w z A ev (Y + D) F ≤ 2 * (1 + √2) ^ 2 * (eX w z A ev Y G + eX w z A ev D H) := by
  classical
  let V : Fin 2 → Matrix n n ℂ := ![Y, D]
  let N : Fin 2 → L → Matrix n n ℂ := ![G, H]
  have hV : ∀ i, (V i).PosSemidef := by
    intro i
    fin_cases i
    · exact hY
    · exact hD
  have hN : ∀ i, IsPOVM (N i) := by
    intro i
    fin_cases i
    · exact hG
    · exact hH
  obtain ⟨F, hF, _, h⟩ := Merge.merge w hw (fun j P => ev P (z j)) hA hV hN
  have h' := h (fun _ => 1)
  simp only [Fin.sum_univ_two, V, N, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_one, one_smul, one_pow] at h'
  refine ⟨F, hF, ?_⟩
  rw [complete_error_eq w z A ev (Y + D) hF, complete_error_eq w z A ev Y hG,
    complete_error_eq w z A ev D hH]
  linarith


omit [Fintype n] in
private theorem povm_le_one {F : L → Matrix n n ℂ} (hF : IsPOVM F) (P : L) : F P ≤ 1 := by
  classical
  rw [← hF.2, ← Finset.add_sum_erase _ _ (mem_univ P)]
  exact le_add_of_nonneg_right (posSemidef_sum _ fun Q _ => hF.1 Q).nonneg

omit [Fintype n] in
/-- Complete finite-outcome measurements form a compact set. -/
theorem compact_povms [Finite n] : IsCompact {F : L → Matrix n n ℂ | IsPOVM F} := by
  classical
  let _ := Fintype.ofFinite n
  let _ : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
  have hbox : IsCompact (Set.univ.pi fun _ : L => Metric.closedBall (0 : Matrix n n ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hpos : IsClosed (⋂ P, (fun F : L → Matrix n n ℂ => F P) ⁻¹'
      {M : Matrix n n ℂ | M.PosSemidef}) :=
    isClosed_iInter fun P =>
      (isClosed_setOfPred_posSemidef (n := n) (R := ℂ)).preimage (continuous_apply P)
  have hsum : IsClosed {F : L → Matrix n n ℂ | ∑ P, F P = 1} :=
    isClosed_eq (continuous_finsetSum _ fun P _ => continuous_apply P) continuous_const
  refine hbox.of_isClosed_subset ?_ ?_
  · have hset : {F : L → Matrix n n ℂ | IsPOVM F} =
        (⋂ P, (fun F : L → Matrix n n ℂ => F P) ⁻¹' {M : Matrix n n ℂ | M.PosSemidef}) ∩
          {F : L → Matrix n n ℂ | ∑ P, F P = 1} := by
      ext F
      simp [IsPOVM]
    rw [hset]
    exact hpos.inter hsum
  · intro F hF P _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hF.1 P).nonneg).mpr (povm_le_one hF P)

omit [Fintype S] [DecidableEq S] in
private theorem continuous_eval (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ)
    (ev : L → Z → S) (X : Matrix n n ℂ) :
    Continuous (fun F : L → Matrix n n ℂ => eX w z A ev X F) := by
  unfold eX
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun P _ => Complex.continuous_re.comp ?_
  exact ((continuous_const.matrix_mul (continuous_apply P)).matrix_mul
    continuous_const).matrix_trace

omit [Fintype S] [DecidableEq S] in
/-- The optimal complete predictor in the source exists by compactness and continuity. -/
theorem exists_minimizer [Nonempty L] (w : J → ℝ) (z : J → Z) (A : J → S → Matrix n n ℂ)
    (ev : L → Z → S) (X : Matrix n n ℂ) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ ∀ G, IsPOVM G → eX w z A ev X F ≤ eX w z A ev X G := by
  obtain ⟨F, hF⟩ := some_povm (n := n) (L := L)
  obtain ⟨G, hG, hg⟩ := (compact_povms (n := n) (L := L)).exists_isMinOn
    (f := fun H => eX w z A ev X H)
    ⟨F, hF⟩ (continuous_eval w z A ev X).continuousOn
  exact ⟨G, hG, fun H hH => hg hH⟩

variable {T G : Type*} [Finite T] [DecidableEq T] [Fintype G]

/-- **Section 5 boost.** From a decoder of error `1/384` on low-loss normalized states of the
fresh-block strategy, obtain a complete predictor of error at most `K₁ δ` on the original state.
This combines the already-proved filter iteration with actual positive coefficient matrices,
support-normalized POVMs, and a single merged POVM. -/
theorem boost [Nonempty L] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) {z : J → Z}
    (c : Coupling w z K) {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsProjMeas (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z)) {ev : L → Z → S}
    {χ δ ξ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2) (d : FilterIteration.BlockCheck c A ev χ T G)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hAB : dAB w z A B X = 2 * δ) (hξ : 0 < ξ)
    (decode : ∀ V : Matrix n n ℂ, V.PosSemidef → (V * V).trace.re = 1 → freshLoss c A V ≤ ξ →
      ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX w z A ev V F ≤ 1 / 384)
    (k : ℕ) (hk : 12 * (1 + 8 / ξ) * (3 / 4 : ℝ) ^ k ≤ 1 / 4) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX w z A ev X F ≤ Tensor.K1 (1 / 384) ξ k * δ := by
  obtain ⟨F₀, hF₀, hmin⟩ := exists_minimizer w z A ev X
  let F := FilterIteration.iterate w z B ev F₀ k
  have hi : IsSub F ∧ eX w z A ev X F ≤ (3 / 4) ^ k * eX w z A ev X F₀ + 240 * δ ∧
      hMiss X F ≤ 8 * eX w z A ev X F₀ + (480 * k + 4 * k ^ 2) * δ :=
    FilterIteration.iterated_filter hw hw1 c hA hB hχ0 hχ d hX.isHermitian hAB hF₀.1 hF₀.2 k
  let Y := retained X F
  let D := X - Y
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hD : D.PosSemidef := (residual_pos_and_norm_le hX hi.1).1
  have hwD : (D * D).trace.re ≤ hMiss X F := (residual_pos_and_norm_le hX hi.1).2
  have hAp := fun j => projMeas_isPOVM (hA j)
  obtain ⟨P, hP, hPerr⟩ := retained_error hX.isHermitian hi.1 w z A ev
  have hres := fresh_residual_le c hA hB ev hX hi.1 hP hPerr hAB
  have hθ : (0 : ℝ) ≤ 1 / 384 := by norm_num
  obtain ⟨Q, hQ, hQerr⟩ := fixed_accuracy_residual hw hw1 c hAp ev hθ hξ decode hD
  obtain ⟨H, hH, hHerr⟩ := merge_pair w hw z hAp ev hY hD hP hQ
  have hYX : Y + D = X := by dsimp only [D]; abel
  rw [hYX, hPerr] at hHerr
  have hP0 : 0 ≤ eX w z A ev X F := hPerr ▸ eval_nonneg w hw z hAp ev hY hP
  have hr : 0 ≤ eX w z A ev X F₀ := eval_nonneg w hw z hAp ev hX hF₀
  have hclose := Tensor.closing_estimate hξ hθ hP0 (eval_nonneg w hw z hAp ev hD hQ)
    (hmin H hH) hHerr hQerr hwD hres
  exact ⟨F₀, hF₀, Tensor.r_le_K1 hr hξ hclose hi.2.1 hi.2.2 hk⟩


section PairLaw

variable [Fintype Z] [DecidableEq Z] {μ : Finset Z → ℝ}

omit [Fintype Z] [DecidableEq Z] in
private lemma group_proj (loc : G → Z → S) {E : G → Matrix n n ℂ}
    (hE : IsProjMeas E) (horth : ∀ g g', g ≠ g' → E g * E g' = 0) (x : Z) :
    IsProjMeas (grp loc E x) := by
  refine ⟨fun a => ⟨?_, ?_⟩, (grp_sum loc E x).trans hE.2⟩
  · simp only [grp, conjTranspose_sum, fun g => (hE.1 g).1]
  · rw [grp, Matrix.sum_mul]
    refine sum_congr rfl fun g hg => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem g hg]
    · exact (hE.1 g).2
    · intro g' _ hgg'
      exact horth g g' hgg'.symm

/-- The Section 5 boost for the block law of Appendix B, with the least admissible iteration
count. The decoder hypothesis is imposed only on the normalized fresh-block strategy. -/
theorem boost_pair [Nonempty L] (hμ : IsPairLaw μ) (E : Finset Z → G → Matrix n n ℂ)
    (hE : ∀ b, IsProjMeas (E b)) (horth : ∀ b g g', g ≠ g' → E b g * E b g' = 0)
    (loc : G → Z → S) (ev : L → Z → S) {χ δ ξ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsProjMeas (B z))
    {X : Matrix n n ℂ} (hX : X.PosSemidef)
    (hAB : dAB (FilterIteration.queryWeight μ) Prod.snd
      (fun j => grp loc (E j.1) j.2) B X = 2 * δ) (hξ : 0 < ξ)
    (decode : ∀ V : Matrix n n ℂ, V.PosSemidef → (V * V).trace.re = 1 →
      freshLoss (FilterIteration.pairCoupling hμ) (fun j => grp loc (E j.1) j.2) V ≤ ξ →
      ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX (FilterIteration.queryWeight μ) Prod.snd
        (fun j => grp loc (E j.1) j.2) ev V F ≤ 1 / 384) :
    ∃ F : L → Matrix n n ℂ, IsPOVM F ∧ eX (FilterIteration.queryWeight μ) Prod.snd
      (fun j => grp loc (E j.1) j.2) ev X F ≤
        Tensor.K1 (1 / 384) ξ (Nat.find (Tensor.exists_k ξ)) * δ := by
  have hA : ∀ j : Finset Z × Z, IsProjMeas (grp loc (E j.1) j.2) := fun j =>
    group_proj loc (hE j.1) (horth j.1) j.2
  exact boost (FilterIteration.query_nonneg hμ) (FilterIteration.query_sum hμ)
    (FilterIteration.pairCoupling hμ) hA hB hχ0 hχ
    (FilterIteration.pairBlockCheck hμ E hE horth loc ev hχ0 hlegal)
    hX hAB hξ decode _ (Nat.find_spec (Tensor.exists_k ξ))

end PairLaw

end Papers.LowTotalDegree.ResidualBoost
