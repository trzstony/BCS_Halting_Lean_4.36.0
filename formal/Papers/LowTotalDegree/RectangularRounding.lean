module

public import Papers.LowTotalDegree.BlockRounding
public import Papers.LowTotalDegree.StrategyDistance
import Mathlib.Tactic

/-! Original-space rounding for an arbitrary rectangular coefficient matrix. -/

@[expose] public section

namespace Papers.LowTotalDegree.RectangularRounding

open Matrix Finset Comparison
open _root_.Papers.LowTotalDegree.Dilation
open _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {a b u v L : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype u] [DecidableEq u] [Fintype v] [DecidableEq v] [Fintype L] [DecidableEq L]

/-- The normalized or unnormalized disagreement, with Bob in transpose convention. -/
noncomputable def loss (X : Matrix a b ℂ) (P : L → Matrix a a ℂ) (Q : L → Matrix b b ℂ) : ℝ :=
  (Xᴴ * X).trace.re - ∑ i, (P i * X * Q i * Xᴴ).trace.re

omit [DecidableEq u] [DecidableEq v] in
private lemma hs_adjoint (M : Matrix u v ℂ) : ‖hs Mᴴ‖ = ‖hs M‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_conjTranspose, trace_mul_comm]

omit [DecidableEq u] [DecidableEq v] in
private lemma hs_right {U : Matrix v b ℂ} (hU : Uᴴ * U = 1) (Z : Matrix u b ℂ) :
    ‖hs (Z * Uᴴ)‖ = ‖hs Z‖ := by
  rw [← hs_adjoint, conjTranspose_mul, conjTranspose_conjTranspose, hs_mul_left hU, hs_adjoint]

omit [DecidableEq u] [DecidableEq v] in
private lemma block_trace {E : Matrix u u ℂ} {F : Matrix v v ℂ}
    (hE : Round.IsProj E) (hF : Round.IsProj F)
    (Z : Matrix u v ℂ) : ‖hs (E * Z * F)‖ ^ 2 = (E * Z * F * Zᴴ).trace.re := by
  rw [hs_norm_sq, conjTranspose_mul, conjTranspose_mul, hE.1, hF.1]
  rw [show F * (Zᴴ * E) * (E * Z * F) = F * (Zᴴ * (E * E) * Z * F) by
    simp only [Matrix.mul_assoc], hE.2, trace_mul_comm F]
  rw [Matrix.mul_assoc (Zᴴ * E * Z), hF.2]
  rw [show Zᴴ * E * Z * F = Zᴴ * (E * Z * F) by simp only [Matrix.mul_assoc], trace_mul_comm Zᴴ]

/-- Rectangular list of rejected outcome blocks. -/
noncomputable def reject (E : L → Matrix u u ℂ) (F : L → Matrix v v ℂ) (Z : Matrix u v ℂ) :
    EuclideanSpace ℂ ((L × L) × u × v) :=
  WithLp.toLp 2 fun i => (if i.1.1 = i.1.2 then 0 else E i.1.1 * Z * F i.1.2) i.2.1 i.2.2

omit [DecidableEq u] [DecidableEq v] [Fintype L] in
private lemma reject_sub (E : L → Matrix u u ℂ) (F : L → Matrix v v ℂ) (U V : Matrix u v ℂ) :
    reject E F (U - V) = reject E F U - reject E F V := by
  have h (a b : L) : (if a = b then 0 else E a * (U - V) * F b) =
      (if a = b then 0 else E a * U * F b) - (if a = b then 0 else E a * V * F b) := by
    by_cases hab : a = b <;> simp [hab, Matrix.mul_sub, Matrix.sub_mul]
  simp only [reject, h]
  rfl

omit [DecidableEq u] [DecidableEq v] in
private lemma reject_sq {E : L → Matrix u u ℂ} {F : L → Matrix v v ℂ}
    (hE : ∀ i, Round.IsProj (E i)) (hF : ∀ i, Round.IsProj (F i)) (Z : Matrix u v ℂ) :
    ‖reject E F Z‖ ^ 2 = ∑ i, ∑ j, if i = j then 0 else (E i * Z * F j * Zᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (∑ k : u × v, ‖(if i = j then 0 else E i * Z * F j) k.1 k.2‖ ^ 2) = _
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, ← block_trace (hE i) (hF j), EuclideanSpace.norm_sq_eq]
    rfl

private lemma reject_diffs {E : L → Matrix u u ℂ} {F : L → Matrix v v ℂ}
    (hE : ∀ i, Round.IsProj (E i)) (hF : ∀ i, Round.IsProj (F i))
    (hE1 : ∑ i, E i = 1) (hF1 : ∑ i, F i = 1) (Z : Matrix u v ℂ) :
    ‖reject E F Z‖ ^ 2 = (Z * Zᴴ).trace.re - ∑ i, (E i * Z * F i * Zᴴ).trace.re := by
  rw [reject_sq hE hF Z]
  have heq : ∑ i, ∑ j, E i * Z * F j * Zᴴ = Z * Zᴴ := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, hE1, hF1, Matrix.one_mul, Matrix.mul_one]
  rw [← heq, trace_sum, Complex.re_sum]
  have e (i : L) : (∑ j, E i * Z * F j * Zᴴ).trace.re =
      ∑ j, (E i * Z * F j * Zᴴ).trace.re := by rw [trace_sum, Complex.re_sum]
  simp only [e, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  simp only [ite_true, zero_add, add_sub_cancel_left]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Ne.symm (ne_of_mem_erase hj))]

private lemma reject_le {E : L → Matrix u u ℂ} {F : L → Matrix v v ℂ}
    (hE : ∀ i, Round.IsProj (E i)) (hF : ∀ i, Round.IsProj (F i))
    (hE1 : ∑ i, E i = 1) (hF1 : ∑ i, F i = 1) (Z : Matrix u v ℂ) :
    ‖reject E F Z‖ ≤ ‖hs Z‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [reject_diffs hE hF hE1 hF1, hs_norm_sq, trace_mul_comm, sub_le_self_iff]
  exact sum_nonneg fun i _ => by rw [← block_trace (hE i) (hF i)]; positivity

private lemma reject_eq_loss {E : L → Matrix u u ℂ} {F : L → Matrix v v ℂ}
    (hE : ∀ i, Round.IsProj (E i)) (hF : ∀ i, Round.IsProj (F i))
    (hE1 : ∑ i, E i = 1) (hF1 : ∑ i, F i = 1)
    {V : Matrix u a ℂ} (hV : Vᴴ * V = 1) {U : Matrix v b ℂ} (hU : Uᴴ * U = 1)
    (X : Matrix a b ℂ) :
    ‖reject E F (V * X * Uᴴ)‖ ^ 2 =
      loss X (BlockRounding.compress E V) (BlockRounding.compress F U) := by
  rw [reject_diffs hE hF hE1 hF1, loss]
  congr 1
  · rw [trace_mul_comm, ← hs_norm_sq, hs_right hU, hs_mul_left hV, hs_norm_sq]
  · refine sum_congr rfl fun i _ => ?_
    simp only [BlockRounding.compress, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show E i * (V * X * Uᴴ) * F i * (U * (Xᴴ * Vᴴ)) =
      (E i * V * X * Uᴴ * F i * U * Xᴴ) * Vᴴ by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]

omit [DecidableEq L] in
lemma perturb {E : L → Matrix u u ℂ} {F : L → Matrix v v ℂ}
    (hE : ∀ i, Round.IsProj (E i)) (hF : ∀ i, Round.IsProj (F i))
    (hE1 : ∑ i, E i = 1) (hF1 : ∑ i, F i = 1)
    {V W : Matrix u a ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    {U T : Matrix v b ℂ} (hU : Uᴴ * U = 1) (hT : Tᴴ * T = 1) (X : Matrix a b ℂ) :
    √(loss X (BlockRounding.compress E W) (BlockRounding.compress F T)) ≤
      √(loss X (BlockRounding.compress E V) (BlockRounding.compress F U)) +
        ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * Xᴴ)‖ := by
  classical
  have hsplit : W * X * Tᴴ - V * X * Uᴴ =
      (W - V) * X * Uᴴ + W * (X * (Tᴴ - Uᴴ)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  have hn : ‖hs (W * X * Tᴴ - V * X * Uᴴ)‖ ≤ ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * Xᴴ)‖ := by
    rw [hsplit, hs_add]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [hs_right hU, hs_mul_left hW, ← hs_adjoint ((T - U) * Xᴴ),
      conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose]
  have h := norm_le_norm_add_norm_sub (reject E F (V * X * Uᴴ)) (reject E F (W * X * Tᴴ))
  rw [norm_sub_rev, ← reject_sub] at h
  rw [← reject_eq_loss hE hF hE1 hF1 hW hT, ← reject_eq_loss hE hF hE1 hF1 hV hU,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  linarith [h.trans (add_le_add_right ((reject_le hE hF hE1 hF1 _).trans hn) _)]

omit [DecidableEq L] in
/-- Disagreement for complete measurements is nonnegative on any rectangular coefficient matrix. -/
theorem loss_nonneg (X : Matrix a b ℂ) {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) : 0 ≤ loss X P Q := by
  classical
  obtain ⟨hV, hE, hE1, hv⟩ := naimark hP
  obtain ⟨hU, hF, hF1, hu⟩ := naimark hQ
  have h := reject_eq_loss hE hF hE1 hF1 hV hU X
  rw [show BlockRounding.compress naimarkE (naimarkV P) = P from funext hv,
    show BlockRounding.compress naimarkE (naimarkV Q) = Q from funext hu] at h
  rw [← h]
  positivity

/-- The two defects determined by the left and right reduced states. -/
noncomputable def defectAt (ρ : Matrix a a ℂ) (P : L → Matrix a a ℂ) : ℝ :=
  ρ.trace.re - ∑ i, (ρ * (P i * P i)).trace.re

omit [DecidableEq L] in
lemma defect_sum {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) (X : Matrix a b ℂ) :
    defectAt (X * Xᴴ) P + defectAt (Xᴴ * X) Q ≤ 2 * loss X P Q := by
  have key (i : L) : ‖hs (P i * X - X * Q i)‖ ^ 2 =
      ((X * Xᴴ) * (P i * P i)).trace.re + ((Xᴴ * X) * (Q i * Q i)).trace.re -
        2 * (P i * X * Q i * Xᴴ).trace.re := by
    rw [hs_norm_sq]
    simp only [conjTranspose_sub, conjTranspose_mul, (hP.1 i).isHermitian.eq,
      (hQ.1 i).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hPP : (Xᴴ * P i * (P i * X)).trace = (X * Xᴴ * (P i * P i)).trace := by
      rw [show Xᴴ * P i * (P i * X) = Xᴴ * ((P i * P i) * X) by simp only [Matrix.mul_assoc],
        trace_mul_comm Xᴴ, Matrix.mul_assoc (P i * P i), trace_mul_comm (P i * P i)]
    have hQQ : (Q i * Xᴴ * (X * Q i)).trace = (Xᴴ * X * (Q i * Q i)).trace := by
      rw [show Q i * Xᴴ * (X * Q i) = Q i * (Xᴴ * X * Q i) by simp only [Matrix.mul_assoc],
        trace_mul_comm (Q i), Matrix.mul_assoc]
    have hPQ : (Xᴴ * P i * (X * Q i)).trace = (P i * X * Q i * Xᴴ).trace := by
      rw [show Xᴴ * P i * (X * Q i) = Xᴴ * (P i * X * Q i) by simp only [Matrix.mul_assoc],
        trace_mul_comm Xᴴ]
    have hQP : (Q i * Xᴴ * (P i * X)).trace = (P i * X * Q i * Xᴴ).trace := by
      rw [trace_mul_comm (Q i * Xᴴ)]
      simp only [Matrix.mul_assoc]
    rw [hPP, hQQ, hPQ, hQP]
    ring
  have hn : 0 ≤ ∑ i, ‖hs (P i * X - X * Q i)‖ ^ 2 := by positivity
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hn
  unfold defectAt loss
  rw [trace_mul_comm X]
  linarith

lemma rounded_norm_sq {r s t : Type*} [Fintype r] [Fintype s] [Fintype t]
    (V W : Matrix r s ℂ) (Y : Matrix s t ℂ) :
    ‖hs ((W - V) * Y)‖ ^ 2 = ((V - W) * (Y * Yᴴ) * (V - W)ᴴ).trace.re := by
  rw [← neg_sub, Matrix.neg_mul]
  change ‖-hs ((V - W) * Y)‖ ^ 2 = _
  rw [norm_neg, hs_norm_sq, trace_mul_comm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq L] in
/-- The two rounded measurements act on the original, potentially distinct, index spaces. -/
theorem round_original {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) (X : Matrix a b ℂ) (hX1 : (Xᴴ * X).trace = 1) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      loss X P' Q ≤ 9 * loss X P Q ∧ loss X P Q' ≤ 9 * loss X P Q ∧
        loss X P' Q' ≤ 16 * loss X P Q := by
  classical
  let E := naimarkE (n := a) (G := L)
  let F := naimarkE (n := b) (G := L)
  let V := naimarkV P
  let U := naimarkV Q
  obtain ⟨hV, hE, hE1, hPV⟩ := naimark hP
  obtain ⟨hU, hF, hF1, hQU⟩ := naimark hQ
  have hp : BlockRounding.compress E V = P := funext hPV
  have hq : BlockRounding.compress F U = Q := funext hQU
  let DP := defectAt (X * Xᴴ) P
  let DQ := defectAt (Xᴴ * X) Q
  have hX1' : (X * Xᴴ).trace = 1 := by rwa [trace_mul_comm]
  obtain ⟨W, hW, hWP, hW1, hw⟩ := Round.round_isometry hV hE hE1
    (posSemidef_self_mul_conjTranspose X) hX1'
  obtain ⟨T, hT, hTQ, hT1, ht⟩ := Round.round_isometry hU hF hF1
    (posSemidef_conjTranspose_mul_self X) hX1
  let P' := BlockRounding.compress E W
  let Q' := BlockRounding.compress F T
  have hP' : IsProjMeas P' := ⟨hWP, hW1⟩
  have hQ' : IsProjMeas Q' := ⟨hTQ, hT1⟩
  have hpCost : ‖hs ((W - V) * X)‖ ^ 2 ≤ 2 * DP := by
    dsimp only [DP]
    rw [rounded_norm_sq V W X, defectAt, hX1', Complex.one_re]
    simpa only [← hPV] using hw
  have hqCost : ‖hs ((T - U) * Xᴴ)‖ ^ 2 ≤ 2 * DQ := by
    dsimp only [DQ]
    rw [rounded_norm_sq U T Xᴴ, conjTranspose_conjTranspose, defectAt, hX1, Complex.one_re]
    simpa only [← hQU] using ht
  have hP0 : 0 ≤ DP := by linarith [sq_nonneg ‖hs ((W - V) * X)‖]
  have hQ0 : 0 ≤ DQ := by linarith [sq_nonneg ‖hs ((T - U) * Xᴴ)‖]
  have hcost := Tensor.rounding_costs (loss_nonneg X hP hQ) hP0 hQ0 (defect_sum hP hQ X)
  have hPP : √(loss X P' Q) ≤ √(loss X P Q) + √(2 * DP) := by
    have h := perturb hE hF hE1 hF1 hV hW hU hU X
    change √(loss X P' (BlockRounding.compress F U)) ≤ √(loss X
      (BlockRounding.compress E V) (BlockRounding.compress F U)) +
      ‖hs ((W - V) * X)‖ + ‖hs ((U - U) * Xᴴ)‖ at h
    simp only [hq, hp, sub_self, Matrix.zero_mul, show hs (0 : Matrix (b × L) a ℂ) = 0 from rfl,
      norm_zero, add_zero] at h
    exact h.trans (add_le_add_right (Real.le_sqrt_of_sq_le hpCost) _)
  have hQQ : √(loss X P Q') ≤ √(loss X P Q) + √(2 * DQ) := by
    have h := perturb hE hF hE1 hF1 hV hV hU hT X
    change √(loss X (BlockRounding.compress E V) Q') ≤ √(loss X
      (BlockRounding.compress E V) (BlockRounding.compress F U)) +
      ‖hs ((V - V) * X)‖ + ‖hs ((T - U) * Xᴴ)‖ at h
    simp only [hq, hp, sub_self, Matrix.zero_mul, show hs (0 : Matrix (a × L) b ℂ) = 0 from rfl,
      norm_zero, add_zero] at h
    exact h.trans (add_le_add_right (Real.le_sqrt_of_sq_le hqCost) _)
  have hBoth : √(loss X P' Q') ≤ √(loss X P Q) + √(2 * DP) + √(2 * DQ) := by
    have h := perturb hE hF hE1 hF1 hV hW hU hT X
    change √(loss X P' Q') ≤ √(loss X (BlockRounding.compress E V)
      (BlockRounding.compress F U)) + ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * Xᴴ)‖ at h
    rw [hp, hq] at h
    exact h.trans (add_le_add (add_le_add_right (Real.le_sqrt_of_sq_le hpCost) _)
      (Real.le_sqrt_of_sq_le hqCost))
  have hp' := ResidualBoost.projMeas_isPOVM hP'
  have hq' := ResidualBoost.projMeas_isPOVM hQ'
  have square {q : ℝ} (hq : 0 ≤ q) {r : ℝ} (hr : √q ≤ r) : q ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rwa [Real.sq_sqrt hq] at h
  exact ⟨P', Q', hP', hQ', (square (loss_nonneg X hp' hQ) hPP).trans hcost.1,
    (square (loss_nonneg X hP hq') hQQ).trans hcost.2.1,
    (square (loss_nonneg X hp' hq') hBoth).trans hcost.2.2⟩


section Predictions

open PGM

variable {J Z S : Type} [Fintype J] [Fintype S] [DecidableEq S]

/-- Error of a complete right-side word predictor on the original rectangular coefficient. -/
noncomputable def evalLoss (w : J → ℝ) (z : J → Z) (A : J → S → Matrix a a ℂ)
    (ev : L → Z → S) (X : Matrix a b ℂ) (Q : L → Matrix b b ℂ) : ℝ :=
  ∑ j, w j * loss X (A j) (grp ev Q (z j))

omit [DecidableEq L] in
/-- Whole-word PGM on the original left space. -/
theorem pgm_word [Nonempty L] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix a a ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    (X : Matrix a b ℂ) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q)
    (hsep : ∀ a b, a ≠ b → (1 : ℝ) / 2 ≤
      ∑ j, w j * (if ev a (z j) = ev b (z j) then 0 else 1)) :
    ∃ P : L → Matrix a a ℂ, IsPOVM P ∧ loss X P Q ≤ 4 * evalLoss w z A ev X Q := by
  classical
  let σ := fun i => X * Q i * Xᴴ
  have hσ : ∀ i, (σ i).PosSemidef := fun i => (hQ.1 i).mul_mul_conjTranspose_same X
  let P₀ : L := Classical.choice inferInstance
  let c : L → ℝ := fun i => if i = P₀ then 1 else 0
  have hc : ∀ i, 0 ≤ c i := fun i => by
    unfold c
    split <;> norm_num
  have hc1 : ∑ i, c i = 1 := by simp [c]
  have htot : (∑ i, σ i).trace.re = (Xᴴ * X).trace.re := by
    simp only [σ]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hQ.2, Matrix.mul_one, trace_mul_comm]
  have hpre j i : ∑ k ∈ univ.filter (fun k => ev k (z j) = i), σ k =
      X * grp ev Q (z j) i * Xᴴ := by
    simp only [σ, grp, Matrix.mul_sum, Matrix.sum_mul]
  have h := (pgm_lemma hσ hc hc1 w hw (fun j P => ev P (z j)) A hA).2 (1 / 2) (by norm_num) hsep
  simp only [hpre, htot, σ, ← Matrix.mul_assoc] at h
  change loss X (pgm σ c) Q ≤ 2 * evalLoss w z A ev X Q / (1 / 2) at h
  exact ⟨pgm σ c, pgm_isPOVM hσ hc hc1, by linarith⟩

variable [Fintype Z] [DecidableEq Z] {G : Type} [Fintype G]

omit [DecidableEq L] [DecidableEq Z] [Fintype Z] in
private lemma grouped_mixed_error (loc : G → Z → S) (ev : L → Z → S) (x : Z)
    {E : G → Matrix a a ℂ} (hE : IsPOVM E) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q)
    (X : Matrix a b ℂ) :
    loss X (grp loc E x) (grp ev Q x) =
      ∑ g, ∑ P, if loc g x = ev P x then 0 else (E g * X * Q P * Xᴴ).trace.re := by
  have hmat : ∑ g, ∑ P, E g * X * Q P * Xᴴ = X * Xᴴ := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, hQ.2, hE.2, Matrix.mul_one, Matrix.one_mul]
  have htot : (Xᴴ * X).trace.re = ∑ g, ∑ P, (E g * X * Q P * Xᴴ).trace.re := by
    rw [trace_mul_comm Xᴴ X, ← hmat, trace_sum, Complex.re_sum]
    exact sum_congr rfl fun g _ => by rw [trace_sum, Complex.re_sum]
  have hsum : ∑ a, (grp loc E x a * X * grp ev Q x a * Xᴴ).trace.re =
      ∑ g, ∑ P, if loc g x = ev P x then (E g * X * Q P * Xᴴ).trace.re else 0 := by
    calc _ = ∑ g, (E g * X * grp ev Q x (loc g x) * Xᴴ).trace.re := by
          rw [sum_eval loc x (fun a g => (E g * X * grp ev Q x a * Xᴴ).trace.re)]
          exact sum_congr rfl fun a _ => by
            simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
            exact Finset.sum_comm
      _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
          rw [Finset.sum_filter]
          exact sum_congr rfl fun P _ => by
            by_cases h : loc g x = ev P x <;> simp [h, eq_comm]
  rw [loss, htot, hsum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun P _ => by
    by_cases h : loc g x = ev P x <;> simp [h]

/-- The probability that Alice's legal local word is not Bob's word restricted to the block. -/
noncomputable def wholeBlockLoss (μ : Finset Z → ℝ) (E : Finset Z → G → Matrix a a ℂ)
    (loc : G → Z → S) (ev : L → Z → S) (X : Matrix a b ℂ) (Q : L → Matrix b b ℂ) : ℝ := by
  classical
  exact ∑ b, μ b * ∑ g, ∑ P, if ∃ x ∈ b, loc g x ≠ ev P x then
    (E b g * X * Q P * Xᴴ).trace.re else 0

omit [DecidableEq L] in
/-- Local code distance turns doubled mean point disagreement into a whole-block bound. -/
theorem whole_block_le {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    {E : Finset Z → G → Matrix a a ℂ} (hE : ∀ b, IsPOVM (E b))
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ : χ ≤ 1 / 2)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    (X : Matrix a b ℂ) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) :
    wholeBlockLoss μ E loc ev X Q ≤
      2 * ∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
        loss X (grp loc (E j.1) j.2) (grp ev Q j.2) := by
  classical
  let p := fun b g P => (E b g * X * Q P * Xᴴ).trace.re
  have hp b g P : 0 ≤ p b g P := by
    change 0 ≤ ((E b g) * X * Q P * Xᴴ).trace.re
    rw [Matrix.mul_assoc (E b g), Matrix.mul_assoc (E b g)]
    exact re_trace_mul_nonneg ((hE b).1 g) (by
      simpa only [Matrix.mul_assoc] using (hQ.1 P).mul_mul_conjTranspose_same X)
  rw [wholeBlockLoss]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hμb : μ b = 0
  · simp [FilterIteration.queryWeight, hμb]
  have hb' : (2 : ℝ) ≤ b.card := by exact_mod_cast hμ.two_le_of_ne_zero b hμb
  have hb : (0 : ℝ) < b.card := by linarith
  have heq : (∑ x, FilterIteration.queryWeight μ (b, x) *
      loss X (grp loc (E b) x) (grp ev Q x)) =
      μ b * ∑ g, ∑ P, (((b.filter fun x => loc g x ≠ ev P x).card : ℝ) / b.card) * p b g P := by
    simp_rw [grouped_mixed_error loc ev _ (hE b) hQ X, FilterIteration.queryWeight]
    change (∑ x, μ b * ((if x ∈ b then 1 else 0) / b.card) *
      ∑ g, ∑ P, if loc g x = ev P x then 0 else p b g P) = _
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun P _ => ?_
    have hterm (x : Z) : ((if x ∈ b then (1 : ℝ) else 0) / b.card) *
        (if loc g x = ev P x then 0 else p b g P) =
        ((if x ∈ b ∧ loc g x ≠ ev P x then 1 else 0) / b.card) * p b g P := by
      by_cases hx : x ∈ b <;> by_cases hx' : loc g x = ev P x <;> simp [hx, hx']
    rw [sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_boole]
    have hfilter : (univ.filter fun x => x ∈ b ∧ loc g x ≠ ev P x) =
        b.filter fun x => loc g x ≠ ev P x := by
      ext x
      simp
    rw [hfilter]
  rw [heq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg b)
  rw [Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun P _ => ?_
  change (if ∃ x ∈ b, loc g x ≠ ev P x then p b g P else 0) ≤
    2 * ((_ / (b.card : ℝ)) * p b g P)
  by_cases hbad : ∃ x ∈ b, loc g x ≠ ev P x
  · rw [ite_eq_left hbad]
    by_cases hzero : E b g = 0
    · simp [p, hzero]
    · obtain ⟨x, hx, hx'⟩ := hbad
      have ha := hlegal b g P x hμb hzero hx hx'
      have hsplit := Finset.card_filter_add_card_filter_not (s := b) (fun z => loc g z = ev P z)
      have hsplit' : (((b.filter fun z => loc g z = ev P z).card : ℕ) : ℝ) +
          ((b.filter fun z => loc g z ≠ ev P z).card : ℝ) = b.card := by exact_mod_cast hsplit
      have hlow : (1 : ℝ) ≤ 2 * (((b.filter fun z => loc g z ≠ ev P z).card : ℝ) / b.card) := by
        rw [← mul_div_assoc, le_div_iff₀ hb]
        have he := mul_le_mul_of_nonneg_right hχ (by linarith : (0 : ℝ) ≤ b.card - 1)
        linarith
      rw [← mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlow (hp b g P)
  · rw [ite_eq_right hbad]
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (by positivity) hb.le) (hp b g P))




private lemma loss_offdiag (X : Matrix a b ℂ) {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) :
    loss X P Q = ∑ i, ∑ j, if i = j then 0 else (P i * X * Q j * Xᴴ).trace.re := by
  have h := grouped_mixed_error (Z := Unit) (S := L) (fun i _ => i) (fun i _ => i) ()
    hP hQ X
  have hp : grp (fun (i : L) (_ : Unit) => i) P () = P := by
    funext i
    rw [grp, Finset.sum_filter]
    simp
  have hq : grp (fun (i : L) (_ : Unit) => i) Q () = Q := by
    funext i
    rw [grp, Finset.sum_filter]
    simp
  rwa [hp, hq] at h

omit [DecidableEq L] [Fintype Z] [DecidableEq Z] in
private lemma grouped_le (X : Matrix a b ℂ) {P : L → Matrix a a ℂ} (hP : IsPOVM P)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) (ev : L → Z → S) (x : Z) :
    loss X (grp ev P x) (grp ev Q x) ≤ loss X P Q := by
  classical
  rw [grouped_mixed_error ev ev x hP hQ X, loss_offdiag X hP hQ]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij]
    by_cases hev : ev i x = ev j x
    · rw [ite_eq_left hev]
      simpa only [Matrix.mul_assoc] using re_trace_mul_nonneg (hP.1 i)
        ((hQ.1 j).mul_mul_conjTranspose_same X)
    · rw [ite_eq_right hev]

omit [DecidableEq L] [Fintype Z] [DecidableEq Z] in
lemma avg_group_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (z : J → Z) (ev : L → Z → S) (X : Matrix a b ℂ)
    {P : L → Matrix a a ℂ} (hP : IsPOVM P) {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) :
    ∑ j, w j * loss X (grp ev P (z j)) (grp ev Q (z j)) ≤ loss X P Q := by
  calc _ ≤ ∑ j, w j * loss X P Q :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (grouped_le X hP hQ ev (z j)) (hw j)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

omit [DecidableEq S] in
theorem avg_chain (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (X : Matrix a b ℂ)
    {M P : J → S → Matrix a a ℂ} (hM : ∀ j, IsPOVM (M j)) (hP : ∀ j, IsPOVM (P j))
    {N Q : J → S → Matrix b b ℂ} (hN : ∀ j, IsPOVM (N j)) (hQ : ∀ j, IsPOVM (Q j)) :
    ∑ j, w j * loss X (M j) (Q j) ≤ 3 * ((∑ j, w j * loss X (M j) (N j)) +
      (∑ j, w j * loss X (P j) (N j)) + (∑ j, w j * loss X (P j) (Q j))) := by
  calc _ ≤ ∑ j, w j * (3 * (loss X (M j) (N j) + loss X (P j) (N j) +
        loss X (P j) (Q j))) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
          simpa only [loss, StrategyMatrix.rectLoss] using
            StrategyMatrix.rect_chain3 X (hM j) (hN j) (hP j) (hQ j)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring

omit [DecidableEq L] in
/-- The three conclusions with projective predictors on the original distinct spaces.
Alice and Bob's input measurements are arbitrary POVMs; their loss is their actual
opposite-side disagreement. -/
theorem finalize [Nonempty L] {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    {E : Finset Z → G → Matrix a a ℂ} (hE : ∀ T, IsPOVM (E T))
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hev : Function.Injective ev)
    (hglobal : ∀ T i j, μ T ≠ 0 → (∃ x ∈ T, ev i x ≠ ev j x) →
      ((T.filter fun z => ev i z = ev j z).card : ℝ) ≤ χ * ((T.card : ℝ) - 1))
    (hlegal : ∀ T g P x, μ T ≠ 0 → E T g ≠ 0 → x ∈ T → loc g x ≠ ev P x →
      ((T.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((T.card : ℝ) - 1))
    {B : Z → S → Matrix b b ℂ} (hB : ∀ z, IsPOVM (B z))
    (X : Matrix a b ℂ) (hX1 : (Xᴴ * X).trace = 1)
    {Q : L → Matrix b b ℂ} (hQ : IsPOVM Q) {δ K₁ : ℝ} (hδ : 0 ≤ δ)
    (hAB : (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
      loss X (grp loc (E j.1) j.2) (B j.2)) = δ)
    (hr : evalLoss (FilterIteration.queryWeight μ) Prod.snd
      (fun j => grp loc (E j.1) j.2) ev X Q ≤ K₁ * δ) :
    ∃ (P' : L → Matrix a a ℂ) (Q' : L → Matrix b b ℂ), IsProjMeas P' ∧ IsProjMeas Q' ∧
      (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j * loss X (grp ev P' j.2) (B j.2)) ≤
        256 * (1 + K₁) * δ ∧ loss X P' Q' ≤ 256 * (1 + K₁) * δ ∧
      wholeBlockLoss μ E loc ev X Q' ≤ 256 * (1 + K₁) * δ := by
  let w := FilterIteration.queryWeight μ
  let A : Finset Z × Z → S → Matrix a a ℂ := fun j => grp loc (E j.1) j.2
  have hA : ∀ j, IsPOVM (A j) := fun j => Merge.group_isPOVM (fun x g => loc g x) (hE j.1) j.2
  have hw := FilterIteration.query_nonneg hμ
  have hw1 := FilterIteration.query_sum hμ
  obtain ⟨P, hP, hv⟩ := pgm_word w hw Prod.snd hA ev X hQ
    (BlockRounding.eval_separated hμ ev hev hχ0 hχ hglobal)
  obtain ⟨P', Q', hP', hQ', hP'Q, hPQ', hP'Q'⟩ := round_original hP hQ X hX1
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
  let r := evalLoss w Prod.snd A ev X Q
  let v := loss X P Q
  have hr0 : 0 ≤ r := sum_nonneg fun j _ => mul_nonneg (hw j) (loss_nonneg X (hA j) (ht hQ j))
  have H1 : ∑ j, w j * loss X (PP j) (QQ j) ≤ 9 * v :=
    (avg_group_le w hw hw1 Prod.snd ev X hP'p hQ).trans hP'Q
  have H2 : ∑ j, w j * loss X (A j) (QQ j) = r := rfl
  have H3 : ∑ j, w j * loss X (A j) (B j.2) = δ := hAB
  have H4 : ∑ j, w j * loss X (PQ j) (QQ j) ≤ v := avg_group_le w hw hw1 Prod.snd ev X hP hQ
  have H5 : ∑ j, w j * loss X (PQ j) (QP j) ≤ 9 * v :=
    (avg_group_le w hw hw1 Prod.snd ev X hP hQ'p).trans hPQ'
  have hc1 := avg_chain w hw X (hl hP'p) hA (ht hQ) (fun j => hB j.2)
  have hc2 := avg_chain w hw X hA (hl hP) (ht hQ) (ht hQ'p)
  have hv1 : ∑ j, w j * loss X (PP j) (B j.2) ≤ 3 * (9 * v + r + δ) := by
    change (∑ j, w j * loss X (PP j) (B j.2)) ≤
      3 * ((∑ j, w j * loss X (PP j) (QQ j)) +
        (∑ j, w j * loss X (A j) (QQ j)) + (∑ j, w j * loss X (A j) (B j.2))) at hc1
    linarith
  have hv3 : wholeBlockLoss μ E loc ev X Q' ≤ 2 * (3 * (r + 10 * v)) := by
    refine (whole_block_le hμ hE loc ev hχ hlegal X hQ'p).trans ?_
    change (∑ j, w j * loss X (A j) (QP j)) ≤
      3 * ((∑ j, w j * loss X (A j) (QQ j)) +
        (∑ j, w j * loss X (PQ j) (QQ j)) + (∑ j, w j * loss X (PQ j) (QP j))) at hc2
    change 2 * (∑ j, w j * loss X (A j) (QP j)) ≤ _
    linarith
  exact ⟨P', Q', hP', hQ', Tensor.block_constants hδ hr0 hr hv hv1 hP'Q' hv3⟩

end Predictions

end Papers.LowTotalDegree.RectangularRounding
