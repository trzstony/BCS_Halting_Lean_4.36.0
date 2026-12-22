module

public import Papers.LowTotalDegree.ResidualBoost
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-!
# Projective finalization of the block reduction

Section 6 of revised `tensor-stability.tex`. Work first in the coefficient-matrix convention.
The rejection vector is the list of off-diagonal blocks in the common Naimark enlargement.
-/

@[expose] public section

namespace Papers.LowTotalDegree.BlockRounding

open Matrix Finset Comparison
open _root_.Papers.LowTotalDegree.Dilation
open _root_.Papers.LowTotalDegree.Filter
open scoped MatrixOrder ComplexOrder

variable {n m L S Z J : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype J]

omit [DecidableEq m] [DecidableEq n] in
private lemma hs_adjoint (M : Matrix m n ℂ) : ‖hs Mᴴ‖ = ‖hs M‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [hs_norm_sq, hs_norm_sq, conjTranspose_conjTranspose, trace_mul_comm]

omit [DecidableEq m] in
private lemma hs_right_isometry {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) (Z : Matrix m n ℂ) :
    ‖hs (Z * Uᴴ)‖ = ‖hs Z‖ := by
  rw [← hs_adjoint, conjTranspose_mul, conjTranspose_conjTranspose, hs_mul_left hU, hs_adjoint]

omit [DecidableEq m] in
private lemma block_trace {E F : Matrix m m ℂ} (hE : Round.IsProj E) (hF : Round.IsProj F)
    (Z : Matrix m m ℂ) : ‖hs (E * Z * F)‖ ^ 2 = (E * Z * F * Zᴴ).trace.re := by
  classical
  rw [hs_norm_sq, conjTranspose_mul, conjTranspose_mul, hE.1, hF.1]
  rw [show F * (Zᴴ * E) * (E * Z * F) = F * (Zᴴ * (E * E) * Z * F) by
    simp only [Matrix.mul_assoc], hE.2, trace_mul_comm F]
  rw [Matrix.mul_assoc (Zᴴ * E * Z), hF.2]
  rw [show Zᴴ * E * Z * F = Zᴴ * (E * Z * F) by simp only [Matrix.mul_assoc], trace_mul_comm Zᴴ]

/-- The list of rejected outcome blocks in the fixed projective dilation. -/
noncomputable def reject (E : L → Matrix m m ℂ) (Z : Matrix m m ℂ) :
    EuclideanSpace ℂ ((L × L) × m × m) :=
  vecList fun i : L × L => if i.1 = i.2 then 0 else E i.1 * Z * E i.2

omit [DecidableEq m] [Fintype L] in
private lemma reject_sub (E : L → Matrix m m ℂ) (U V : Matrix m m ℂ) :
    reject E (U - V) = reject E U - reject E V := by
  have h (a b : L) : (if a = b then 0 else E a * (U - V) * E b) =
      (if a = b then 0 else E a * U * E b) - (if a = b then 0 else E a * V * E b) := by
    by_cases hab : a = b <;> simp [hab, Matrix.mul_sub, Matrix.sub_mul]
  simp only [reject, h]
  rfl

omit [DecidableEq m] in
private lemma reject_sq {E : L → Matrix m m ℂ} (hE : ∀ a, Round.IsProj (E a))
    (Z : Matrix m m ℂ) :
    ‖reject E Z‖ ^ 2 = ∑ a, ∑ b, if a = b then 0 else (E a * Z * E b * Zᴴ).trace.re := by
  rw [reject, @norm_sq_eq_re_inner ℂ, inner_vecList, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    change ((E a * Z * E b)ᴴ * (E a * Z * E b)).trace.re = _
    rw [← hs_norm_sq, block_trace (hE a) (hE b)]

private lemma reject_le {E : L → Matrix m m ℂ} (hE : ∀ a, Round.IsProj (E a))
    (hE1 : ∑ a, E a = 1) (Z : Matrix m m ℂ) : ‖reject E Z‖ ≤ ‖hs Z‖ := by
  have h : ‖reject E Z‖ ^ 2 ≤ ‖hs Z‖ ^ 2 := by
    rw [reject_sq hE, hs_norm_sq, trace_mul_comm]
    have heq : ∑ a, ∑ b, E a * Z * E b * Zᴴ = Z * Zᴴ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hE1, Matrix.one_mul, Matrix.mul_one]
    rw [← heq, trace_sum, Complex.re_sum]
    refine sum_le_sum fun a _ => ?_
    rw [trace_sum, Complex.re_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases h : a = b
    · rw [ite_eq_left h, ← block_trace (hE a) (hE b)]
      positivity
    · simp [h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp h

/-- Compression through an isometry of a common measurement. -/
def compress (E : L → Matrix m m ℂ) (V : Matrix m n ℂ) (a : L) : Matrix n n ℂ :=
  Vᴴ * E a * V

omit [Fintype n] [DecidableEq L] in
private lemma compress_povm {E : L → Matrix m m ℂ} (hE : ∀ a, Round.IsProj (E a))
    (hE1 : ∑ a, E a = 1) {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : IsPOVM (compress E V) := by
  refine ⟨fun a => (hE a).posSemidef.conjTranspose_mul_mul_same V, ?_⟩
  change (∑ a, Vᴴ * E a * V) = 1
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hE1, Matrix.mul_one, hV]

private lemma reject_eq_dsq {E : L → Matrix m m ℂ} (hE : ∀ a, Round.IsProj (E a))
    (hE1 : ∑ a, E a = 1) {V U : Matrix m n ℂ} (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ‖reject E (V * X * Uᴴ)‖ ^ 2 = dsq X (compress E V) (compress E U) := by
  rw [reject_sq hE, Merge.dsq_eq_offDiag (compress_povm hE hE1 hV)
    (compress_povm hE hE1 hU) hX]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, Merge.trace_blk (compress_povm hE hE1 hV)
      (compress_povm hE hE1 hU) hX]
    simp only [compress, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq]
    rw [show E a * (V * X * Uᴴ) * E b * (U * (X * Vᴴ)) =
      (E a * V * X * Uᴴ * E b * U * X) * Vᴴ by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]

omit [DecidableEq L] in
private lemma reject_perturbation {E : L → Matrix m m ℂ} (hE : ∀ a, Round.IsProj (E a))
    (hE1 : ∑ a, E a = 1) {V U W T : Matrix m n ℂ} (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1)
    (hW : Wᴴ * W = 1) (hT : Tᴴ * T = 1) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    √(dsq X (compress E W) (compress E T)) ≤
      √(dsq X (compress E V) (compress E U)) + ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * X)‖ := by
  classical
  have hsplit : W * X * Tᴴ - V * X * Uᴴ =
      (W - V) * X * Uᴴ + W * (X * (Tᴴ - Uᴴ)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  have hn : ‖hs (W * X * Tᴴ - V * X * Uᴴ)‖ ≤ ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * X)‖ := by
    rw [hsplit, hs_add]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [hs_right_isometry hU, hs_mul_left hW, ← hs_adjoint ((T - U) * X),
      conjTranspose_mul, conjTranspose_sub, hX.eq]
  have h := norm_le_norm_add_norm_sub (reject E (V * X * Uᴴ)) (reject E (W * X * Tᴴ))
  rw [norm_sub_rev, ← reject_sub] at h
  rw [← reject_eq_dsq hE hE1 hW hT hX, ← reject_eq_dsq hE hE1 hV hU hX,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  linarith [h.trans (add_le_add_right ((reject_le hE hE1 _).trans hn) _)]

/-- The state-dependent dilation defect. -/
noncomputable def defect (X : Matrix n n ℂ) (P : L → Matrix n n ℂ) : ℝ :=
  (X * X).trace.re - ∑ a, ((X * X) * (P a * P a)).trace.re

omit [DecidableEq L] in
private lemma defect_budget {P Q : L → Matrix n n ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    defect X P + defect X Q ≤ 2 * dsq X P Q := by
  have key (a : L) : ‖hs (P a * X - X * Q a)‖ ^ 2 =
      ((X * X) * (P a * P a)).trace.re + ((X * X) * (Q a * Q a)).trace.re -
        2 * (P a * X * Q a * X).trace.re := by
    rw [hs_norm_sq]
    simp only [conjTranspose_sub, conjTranspose_mul, hX.eq, (hP.1 a).isHermitian.eq,
      (hQ.1 a).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hPP : (X * P a * (P a * X)).trace = (X * X * (P a * P a)).trace := by
      rw [show X * P a * (P a * X) = X * ((P a * P a) * X) by simp only [Matrix.mul_assoc],
        trace_mul_comm X, Matrix.mul_assoc (P a * P a), trace_mul_comm (P a * P a)]
    have hQQ : (Q a * X * (X * Q a)).trace = (X * X * (Q a * Q a)).trace := by
      rw [show Q a * X * (X * Q a) = Q a * (X * X * Q a) by simp only [Matrix.mul_assoc],
        trace_mul_comm (Q a), Matrix.mul_assoc]
    have hPQ : (X * P a * (X * Q a)).trace = (P a * X * Q a * X).trace := by
      rw [show X * P a * (X * Q a) = X * (P a * X * Q a) by simp only [Matrix.mul_assoc],
        trace_mul_comm X]
    have hQP : (Q a * X * (P a * X)).trace = (P a * X * Q a * X).trace := by
      rw [trace_mul_comm (Q a * X)]
      simp only [Matrix.mul_assoc]
    rw [hPP, hQQ, hPQ, hQP]
    ring
  have hn : 0 ≤ ∑ a, ‖hs (P a * X - X * Q a)‖ ^ 2 := by positivity
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hn
  unfold defect dsq
  linarith

omit [DecidableEq L] in
/-- Both POVMs can be rounded to projectors on the input space. This derives the three rounded
disagreement bounds from the single original word-word disagreement. -/
theorem round_predictors {P Q : L → Matrix n n ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hX1 : (X * X).trace = 1) :
    ∃ P' Q' : L → Matrix n n ℂ, IsProjMeas P' ∧ IsProjMeas Q' ∧
      dsq X P' Q ≤ 9 * dsq X P Q ∧ dsq X P Q' ≤ 9 * dsq X P Q ∧
        dsq X P' Q' ≤ 16 * dsq X P Q := by
  classical
  let E := naimarkE (n := n) (G := L)
  let V := naimarkV P
  let U := naimarkV Q
  obtain ⟨hV, hE, hE1, hPV⟩ := naimark hP
  obtain ⟨hU, _, _, hQU⟩ := naimark hQ
  have hp : compress E V = P := funext hPV
  have hq : compress E U = Q := funext hQU
  have hρ : (X * X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using posSemidef_conjTranspose_mul_self X
  obtain ⟨W, hW, hWP, hW1, hw⟩ := Round.round_isometry hV hE hE1 hρ hX1
  obtain ⟨T, hT, hTQ, hT1, ht⟩ := Round.round_isometry hU hE hE1 hρ hX1
  let P' := compress E W
  let Q' := compress E T
  have hP' : IsProjMeas P' := ⟨hWP, hW1⟩
  have hQ' : IsProjMeas Q' := ⟨hTQ, hT1⟩
  have hnorm (V W : Matrix (n × L) n ℂ) :
      ‖hs ((V - W) * X)‖ ^ 2 = ((V - W) * (X * X) * (V - W)ᴴ).trace.re := by
    rw [hs_norm_sq, trace_mul_comm, conjTranspose_mul, hX.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  have hpCost : ‖hs ((W - V) * X)‖ ^ 2 ≤ 2 * defect X P := by
    have h : ‖hs ((W - V) * X)‖ ^ 2 = ‖hs ((V - W) * X)‖ ^ 2 := by
      rw [← neg_sub, Matrix.neg_mul]
      change ‖-hs ((V - W) * X)‖ ^ 2 = _
      rw [norm_neg]
    rw [h, hnorm, defect, hX1, Complex.one_re]
    simpa only [← hPV] using hw
  have hqCost : ‖hs ((T - U) * X)‖ ^ 2 ≤ 2 * defect X Q := by
    have h : ‖hs ((T - U) * X)‖ ^ 2 = ‖hs ((U - T) * X)‖ ^ 2 := by
      rw [← neg_sub, Matrix.neg_mul]
      change ‖-hs ((U - T) * X)‖ ^ 2 = _
      rw [norm_neg]
    rw [h, hnorm, defect, hX1, Complex.one_re]
    simpa only [← hQU] using ht
  have hP0 : 0 ≤ defect X P := by linarith [sq_nonneg ‖hs ((W - V) * X)‖]
  have hQ0 : 0 ≤ defect X Q := by linarith [sq_nonneg ‖hs ((T - U) * X)‖]
  have hv := dsq_nonneg hX hP hQ
  have hcost := Tensor.rounding_costs hv hP0 hQ0 (defect_budget hP hQ hX.isHermitian)
  have hPP : √(dsq X P' Q) ≤ √(dsq X P Q) + √(2 * defect X P) := by
    have h := reject_perturbation hE hE1 hV hU hW hU hX.isHermitian
    change √(dsq X P' (compress E U)) ≤
      √(dsq X (compress E V) (compress E U)) + ‖hs ((W - V) * X)‖ + ‖hs ((U - U) * X)‖ at h
    simp only [hq, hp, sub_self, Matrix.zero_mul, show hs (0 : Matrix (n × L) n ℂ) = 0 from rfl,
      norm_zero, add_zero] at h
    exact h.trans (add_le_add_right (Real.le_sqrt_of_sq_le hpCost) _)
  have hQQ : √(dsq X P Q') ≤ √(dsq X P Q) + √(2 * defect X Q) := by
    have h := reject_perturbation hE hE1 hV hU hV hT hX.isHermitian
    change √(dsq X (compress E V) Q') ≤
      √(dsq X (compress E V) (compress E U)) + ‖hs ((V - V) * X)‖ + ‖hs ((T - U) * X)‖ at h
    simp only [hq, hp, sub_self, Matrix.zero_mul, show hs (0 : Matrix (n × L) n ℂ) = 0 from rfl,
      norm_zero, add_zero] at h
    exact h.trans (add_le_add_right (Real.le_sqrt_of_sq_le hqCost) _)
  have hBoth : √(dsq X P' Q') ≤ √(dsq X P Q) + √(2 * defect X P) + √(2 * defect X Q) := by
    have h := reject_perturbation hE hE1 hV hU hW hT hX.isHermitian
    change √(dsq X P' Q') ≤
      √(dsq X (compress E V) (compress E U)) + ‖hs ((W - V) * X)‖ + ‖hs ((T - U) * X)‖ at h
    rw [hp, hq] at h
    exact h.trans (add_le_add (add_le_add_right (Real.le_sqrt_of_sq_le hpCost) _)
      (Real.le_sqrt_of_sq_le hqCost))
  have hp' := ResidualBoost.projMeas_isPOVM hP'
  have hq' := ResidualBoost.projMeas_isPOVM hQ'
  have square {u : ℝ} (hu : 0 ≤ u) {a : ℝ} (ha : √u ≤ a) : u ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
    rwa [Real.sq_sqrt hu] at h
  exact ⟨P', Q', hP', hQ', (square (dsq_nonneg hX hp' hQ) hPP).trans hcost.1,
    (square (dsq_nonneg hX hP hq') hQQ).trans hcost.2.1,
    (square (dsq_nonneg hX hp' hq') hBoth).trans hcost.2.2⟩


open PGM

omit [DecidableEq L] in
/-- Grouped measurements cannot disagree more often than the original measurements. -/
theorem grouped_dsq_le {P Q : L → Matrix n n ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (ev : L → Z → S) (z : Z) :
    dsq X (grp ev P z) (grp ev Q z) ≤ dsq X P Q := by
  classical
  let σ := fun a => X * Q a * X
  have htot : ∑ a, σ a = X * X := by
    simp only [σ]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.2, Matrix.mul_one]
  have ht a : ∑ i ∈ univ.filter (fun i => ev i z = a), σ i = X * grp ev Q z a * X := by
    simp only [σ, grp, Matrix.mul_sum, Matrix.sum_mul]
  have h1 := grouped_error_eq σ P hP.2 (fun a => ev a z)
  simp only [ht, htot, σ, ← Matrix.mul_assoc] at h1
  change dsq X (grp ev P z) (grp ev Q z) =
    ∑ a, ∑ b, if ev b z = ev a z then 0 else (P a * X * Q b * X).trace.re at h1
  rw [h1, Merge.dsq_eq_offDiag hP hQ hX]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases hb : b = a
  · subst b
    simp
  · rw [ite_eq_right (Ne.symm hb), Merge.trace_blk hP hQ hX]
    by_cases hba : ev b z = ev a z
    · rw [ite_eq_left hba]
      have hh : (X * Q b * X).PosSemidef := by
        simpa only [hX.eq] using (hQ.1 b).mul_mul_conjTranspose_same X
      simpa only [Matrix.mul_assoc] using re_trace_mul_nonneg (hP.1 a) hh
    · rw [ite_eq_right hba]

omit [DecidableEq L] in
/-- PGM turns a good evaluation predictor for Bob's word ensemble into an Alice word POVM
whose whole-word error against Bob is at most four times the evaluation loss. -/
theorem pgm_word [Nonempty L] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (z : J → Z)
    {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q)
    (hsep : ∀ a b, a ≠ b → (1 : ℝ) / 2 ≤
      ∑ j, w j * (if ev a (z j) = ev b (z j) then 0 else 1)) :
    ∃ P : L → Matrix n n ℂ, IsPOVM P ∧ dsq X P Q ≤ 4 * eX w z A ev X Q := by
  classical
  let σ := fun a => X * Q a * X
  have hσ : ∀ a, (σ a).PosSemidef := fun a => by
    simpa only [σ, hX.eq] using (hQ.1 a).mul_mul_conjTranspose_same X
  let P₀ : L := Classical.choice inferInstance
  let c : L → ℝ := fun a => if a = P₀ then 1 else 0
  have hc : ∀ a, 0 ≤ c a := fun a => by
    unfold c
    split <;> norm_num
  have hc1 : ∑ a, c a = 1 := by simp [c]
  have htot : ∑ a, σ a = X * X := by
    simp only [σ]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.2, Matrix.mul_one]
  have hpre j a : ∑ i ∈ univ.filter (fun i => ev i (z j) = a), σ i =
      X * Merge.group (fun j P => ev P (z j)) Q j a * X := by
    simp only [σ, Merge.group, Matrix.mul_sum, Matrix.sum_mul]
  have h := (pgm_lemma hσ hc hc1 w hw (fun j P => ev P (z j)) A hA).2 (1 / 2) (by norm_num) hsep
  simp only [hpre, htot, σ, ← Matrix.mul_assoc] at h
  change dsq X (pgm σ c) Q ≤ 2 * Merge.eV w A (fun j P => ev P (z j)) X Q / (1 / 2) at h
  rw [← ResidualBoost.complete_error_eq w z A ev X hQ] at h
  exact ⟨pgm σ c, pgm_isPOVM hσ hc hc1, by linarith⟩

omit [DecidableEq S] in
private theorem chain3 {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A B C D : I → S → Matrix n n ℂ} (ha : ∀ i, IsPOVM (A i)) (hb : ∀ i, IsPOVM (B i))
    (hc : ∀ i, IsPOVM (C i)) (hd : ∀ i, IsPOVM (D i))
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    ∑ i, w i * dsq X (A i) (D i) ≤ 3 * ((∑ i, w i * dsq X (A i) (B i)) +
      (∑ i, w i * dsq X (B i) (C i)) + (∑ i, w i * dsq X (C i) (D i))) := by
  have hpt i : dsq X (A i) (D i) ≤ 3 *
      (dsq X (A i) (B i) + dsq X (B i) (C i) + dsq X (C i) (D i)) := by
    have h1 := gram_lemma_triangle hX (ha i) (hb i) (hd i)
    have h2 := gram_lemma_triangle hX (hb i) (hc i) (hd i)
    have h3 : √(dsq X (A i) (D i)) ≤ √(dsq X (A i) (B i)) + √(dsq X (B i) (C i)) +
        √(dsq X (C i) (D i)) := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [Real.sq_sqrt (dsq_nonneg hX (ha i) (hd i))] at hsq
    nlinarith [Real.sq_sqrt (dsq_nonneg hX (ha i) (hb i)),
      Real.sq_sqrt (dsq_nonneg hX (hb i) (hc i)), Real.sq_sqrt (dsq_nonneg hX (hc i) (hd i)),
      sq_nonneg (√(dsq X (A i) (B i)) - √(dsq X (B i) (C i))),
      sq_nonneg (√(dsq X (A i) (B i)) - √(dsq X (C i) (D i))),
      sq_nonneg (√(dsq X (B i) (C i)) - √(dsq X (C i) (D i)))]
  calc _ ≤ ∑ i, w i * (3 * (dsq X (A i) (B i) + dsq X (B i) (C i) +
          dsq X (C i) (D i))) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw i)
    _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring

omit [DecidableEq L] in
private lemma avg_group_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (z : J → Z) (ev : L → Z → S) {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {P Q : L → Matrix n n ℂ} (hP : IsPOVM P) (hQ : IsPOVM Q) :
    ∑ j, w j * dsq X (grp ev P (z j)) (grp ev Q (z j)) ≤ dsq X P Q := by
  calc _ ≤ ∑ j, w j * dsq X P Q :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (grouped_dsq_le hP hQ hX ev (z j)) (hw j)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

omit [DecidableEq L] in
private lemma avg_eval_eq (w : J → ℝ) (z : J → Z) (ev : L → Z → S)
    (X : Matrix n n ℂ) (A : J → S → Matrix n n ℂ) {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q) :
    ∑ j, w j * dsq X (A j) (grp ev Q (z j)) = eX w z A ev X Q :=
  (ResidualBoost.complete_error_eq w z A ev X hQ).symm

omit [DecidableEq L] in
/-- Projective finalization, before converting pointwise block prediction to whole-block
prediction. Produces all point-level and word-word estimates in the proof of the block theorem. -/
theorem finalize_pointwise [Nonempty L] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (z : J → Z) {A : J → S → Matrix n n ℂ} (hA : ∀ j, IsPOVM (A j))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsPOVM (B z)) (ev : L → Z → S)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hX1 : (X * X).trace = 1)
    {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q) {δ K₁ : ℝ} (hδ : 0 ≤ δ)
    (hAB : (∑ j, w j * dsq X (A j) (B (z j))) = δ) (hr : eX w z A ev X Q ≤ K₁ * δ)
    (hsep : ∀ a b, a ≠ b → (1 : ℝ) / 2 ≤
      ∑ j, w j * (if ev a (z j) = ev b (z j) then 0 else 1)) :
    ∃ P' Q' : L → Matrix n n ℂ, IsProjMeas P' ∧ IsProjMeas Q' ∧
      (∑ j, w j * dsq X (grp ev P' (z j)) (B (z j))) ≤ 256 * (1 + K₁) * δ ∧
      dsq X P' Q' ≤ 256 * (1 + K₁) * δ ∧
      2 * (∑ j, w j * dsq X (A j) (grp ev Q' (z j))) ≤ 256 * (1 + K₁) * δ := by
  have hAp := hA
  have hBp := fun j => hB (z j)
  obtain ⟨P, hP, hv⟩ := pgm_word w hw z hAp ev hX.isHermitian hQ hsep
  obtain ⟨P', Q', hP', hQ', hP'Q, hPQ', hP'Q'⟩ := round_predictors hP hQ hX hX1
  have hP'p := ResidualBoost.projMeas_isPOVM hP'
  have hQ'p := ResidualBoost.projMeas_isPOVM hQ'
  let PP := fun j => grp ev P' (z j)
  let QQ := fun j => grp ev Q (z j)
  let PQ := fun j => grp ev P (z j)
  let QP := fun j => grp ev Q' (z j)
  have hgroup {M : L → Matrix n n ℂ} (hM : IsPOVM M) (j : J) : IsPOVM (grp ev M (z j)) :=
    Merge.group_isPOVM (fun j P => ev P (z j)) hM j
  let r := eX w z A ev X Q
  let v := dsq X P Q
  have hr0 : 0 ≤ r := ResidualBoost.eval_nonneg w hw z hAp ev hX hQ
  have H1 : ∑ j, w j * dsq X (PP j) (QQ j) ≤ 9 * v :=
    (avg_group_le w hw hw1 z ev hX.isHermitian hP'p hQ).trans hP'Q
  have H2 : ∑ j, w j * dsq X (A j) (QQ j) = r := avg_eval_eq w z ev X A hQ
  have H3 := hAB
  have H4 : ∑ j, w j * dsq X (PQ j) (QQ j) ≤ v :=
    avg_group_le w hw hw1 z ev hX.isHermitian hP hQ
  have H5 : ∑ j, w j * dsq X (PQ j) (QP j) ≤ 9 * v :=
    (avg_group_le w hw hw1 z ev hX.isHermitian hP hQ'p).trans hPQ'
  have hc1 := chain3 w hw (hgroup hP'p) (hgroup hQ) hAp hBp hX
  have hc2 := chain3 w hw hAp (hgroup hQ) (hgroup hP) (hgroup hQ'p) hX
  have H2' : ∑ j, w j * dsq X (QQ j) (A j) = r := by
    simpa only [dsq_comm X (QQ _) (A _)] using H2
  have H4' : ∑ j, w j * dsq X (QQ j) (PQ j) ≤ v := by
    simpa only [dsq_comm X (QQ _) (PQ _)] using H4
  have hv1 : ∑ j, w j * dsq X (PP j) (B (z j)) ≤ 3 * (9 * v + r + δ) := by
    change (∑ j, w j * dsq X (PP j) (B (z j))) ≤
      3 * ((∑ j, w j * dsq X (PP j) (QQ j)) +
        (∑ j, w j * dsq X (QQ j) (A j)) + (∑ j, w j * dsq X (A j) (B (z j)))) at hc1
    linarith
  have hv3 : 2 * (∑ j, w j * dsq X (A j) (QP j)) ≤ 2 * (3 * (r + 10 * v)) := by
    change (∑ j, w j * dsq X (A j) (QP j)) ≤
      3 * ((∑ j, w j * dsq X (A j) (QQ j)) +
        (∑ j, w j * dsq X (QQ j) (PQ j)) + (∑ j, w j * dsq X (PQ j) (QP j))) at hc2
    linarith
  exact ⟨P', Q', hP', hQ', Tensor.block_constants hδ hr0 hr hv hv1 hP'Q' hv3⟩


section WholeBlock

variable [Fintype Z] [DecidableEq Z] {G : Type*} [Fintype G]

omit [DecidableEq L] [DecidableEq Z] [Fintype Z] in
private lemma grouped_mixed_error (loc : G → Z → S) (ev : L → Z → S) (x : Z)
    {E : G → Matrix n n ℂ} (hE : IsPOVM E) {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q)
    (X : Matrix n n ℂ) :
    dsq X (grp loc E x) (grp ev Q x) =
      ∑ g, ∑ P, if loc g x = ev P x then 0 else (E g * X * Q P * X).trace.re := by
  have hmat : ∑ g, ∑ P, E g * X * Q P * X = X * X := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hQ.2, hE.2, Matrix.mul_one, Matrix.one_mul]
  have htot : (X * X).trace.re = ∑ g, ∑ P, (E g * X * Q P * X).trace.re := by
    rw [← hmat, trace_sum, Complex.re_sum]
    exact sum_congr rfl fun g _ => by rw [trace_sum, Complex.re_sum]
  have hsum : ∑ a, (grp loc E x a * X * grp ev Q x a * X).trace.re =
      ∑ g, ∑ P, if loc g x = ev P x then (E g * X * Q P * X).trace.re else 0 := by
    calc _ = ∑ g, (E g * X * grp ev Q x (loc g x) * X).trace.re := by
          rw [sum_eval loc x (fun a g => (E g * X * grp ev Q x a * X).trace.re)]
          exact sum_congr rfl fun a _ => by
            simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
            exact Finset.sum_comm
      _ = _ := by
          refine sum_congr rfl fun g _ => ?_
          simp only [grp, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
          rw [Finset.sum_filter]
          exact sum_congr rfl fun P _ => by
            by_cases h : loc g x = ev P x <;> simp [h, eq_comm]
  rw [dsq, htot, hsum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun P _ => by
    by_cases h : loc g x = ev P x <;> simp [h]

/-- The probability that Alice's legal local word is not Bob's word restricted to the block. -/
noncomputable def wholeBlockLoss (μ : Finset Z → ℝ) (E : Finset Z → G → Matrix n n ℂ)
    (loc : G → Z → S) (ev : L → Z → S) (X : Matrix n n ℂ) (Q : L → Matrix n n ℂ) : ℝ := by
  classical
  exact ∑ b, μ b * ∑ g, ∑ P, if ∃ x ∈ b, loc g x ≠ ev P x then
    (E b g * X * Q P * X).trace.re else 0

omit [DecidableEq L] in
/-- Local code distance turns doubled mean point disagreement into a whole-block bound. -/
theorem whole_block_le {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    {E : Finset Z → G → Matrix n n ℂ} (hE : ∀ b, IsPOVM (E b))
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ : χ ≤ 1 / 2)
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    {X : Matrix n n ℂ} (hX : X.IsHermitian) {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q) :
    wholeBlockLoss μ E loc ev X Q ≤
      2 * ∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
        dsq X (grp loc (E j.1) j.2) (grp ev Q j.2) := by
  classical
  let p := fun b g P => (E b g * X * Q P * X).trace.re
  have hp b g P : 0 ≤ p b g P := by
    change 0 ≤ ((E b g) * X * Q P * X).trace.re
    rw [Matrix.mul_assoc (E b g), Matrix.mul_assoc (E b g)]
    exact re_trace_mul_nonneg ((hE b).1 g) (by
      simpa only [hX.eq, Matrix.mul_assoc] using (hQ.1 P).mul_mul_conjTranspose_same X)
  rw [wholeBlockLoss]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases hμb : μ b = 0
  · simp [FilterIteration.queryWeight, hμb]
  have hb' : (2 : ℝ) ≤ b.card := by exact_mod_cast hμ.two_le_of_ne_zero b hμb
  have hb : (0 : ℝ) < b.card := by linarith
  have heq : (∑ x, FilterIteration.queryWeight μ (b, x) *
      dsq X (grp loc (E b) x) (grp ev Q x)) =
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


omit [DecidableEq L] [Fintype L] [Fintype S] in
/-- Appendix B gives at least one-half weighted separation of distinct global words. -/
theorem eval_separated {μ : Finset Z → ℝ} (hμ : IsPairLaw μ) (ev : L → Z → S)
    (hev : Function.Injective ev) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hlocal : ∀ b a a', μ b ≠ 0 → (∃ x ∈ b, ev a x ≠ ev a' x) →
      ((b.filter fun z => ev a z = ev a' z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1)) :
    ∀ a b, a ≠ b → (1 : ℝ) / 2 ≤
      ∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
        (if ev a j.2 = ev b j.2 then 0 else 1) := by
  intro a b hab
  have hg := hμ.global_agreement_le (fun he => hab (hev he)) (fun T hT => hlocal T a b hT)
  have hn : (0 : ℝ) < Fintype.card Z := by
    exact_mod_cast (show 0 < Fintype.card Z by have := hμ.two_le_card; omega)
  have hcomp : (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
      (if ev a j.2 = ev b j.2 then 0 else 1)) =
      1 - ((univ.filter fun z => ev a z = ev b z).card : ℝ) / Fintype.card Z := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ x : Z, ∑ T : Finset Z, FilterIteration.queryWeight μ (T, x) *
      (if ev a x = ev b x then 0 else 1)) = _
    have hm (x : Z) : ∑ T, FilterIteration.queryWeight μ (T, x) *
        (if ev a x = ev b x then 0 else 1) =
        (1 / Fintype.card Z : ℝ) * (if ev a x = ev b x then 0 else 1) := by
      rw [← Finset.sum_mul]
      exact congrArg (· * _) (hμ.marginal_eq x)
    simp_rw [hm]
    simp only [← Finset.mul_sum]
    have hs : ∑ x : Z, (if ev a x = ev b x then (0 : ℝ) else 1) =
        ((univ.filter fun x => ev a x ≠ ev b x).card : ℝ) := by
      rw [← Finset.sum_boole]
      exact sum_congr rfl fun x _ => by
        by_cases h : ev a x = ev b x <;> simp [h]
    rw [hs]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset Z))
      (fun z => ev a z = ev b z)
    have he : ((univ.filter fun z => ev a z = ev b z).card : ℝ) +
        ((univ.filter fun z => ev a z ≠ ev b z).card : ℝ) = Fintype.card Z := by
      exact_mod_cast (by simpa only [card_univ] using hsplit)
    field_simp
    linarith
  rw [hcomp]
  have hfac : (1 - 1 / (Fintype.card Z : ℝ)) * χ ≤ χ := by
    have h : 0 ≤ 1 / (Fintype.card Z : ℝ) := by positivity
    nlinarith
  linarith

omit [DecidableEq L] in
/-- All three conclusions of Section 6 in the positive coefficient-matrix convention.
The input is the complete word predictor produced by Section 5; the output consists of the
two projective word measurements and the three operator-probability bounds. -/
theorem finalize_block [Nonempty L] {μ : Finset Z → ℝ} (hμ : IsPairLaw μ)
    {E : Finset Z → G → Matrix n n ℂ} (hE : ∀ b, IsPOVM (E b))
    (loc : G → Z → S) (ev : L → Z → S) {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ ≤ 1 / 2)
    (hev : Function.Injective ev)
    (hglobal : ∀ b a a', μ b ≠ 0 → (∃ x ∈ b, ev a x ≠ ev a' x) →
      ((b.filter fun z => ev a z = ev a' z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    (hlegal : ∀ b g P x, μ b ≠ 0 → E b g ≠ 0 → x ∈ b → loc g x ≠ ev P x →
      ((b.filter fun z => loc g z = ev P z).card : ℝ) ≤ χ * ((b.card : ℝ) - 1))
    {B : Z → S → Matrix n n ℂ} (hB : ∀ z, IsPOVM (B z))
    {X : Matrix n n ℂ} (hX : X.PosSemidef) (hX1 : (X * X).trace = 1)
    {Q : L → Matrix n n ℂ} (hQ : IsPOVM Q) {δ K₁ : ℝ} (hδ : 0 ≤ δ)
    (hAB : (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j *
      dsq X (grp loc (E j.1) j.2) (B j.2)) = δ)
    (hr : eX (FilterIteration.queryWeight μ) Prod.snd (fun j => grp loc (E j.1) j.2)
        ev X Q ≤ K₁ * δ) :
    ∃ P' Q' : L → Matrix n n ℂ, IsProjMeas P' ∧ IsProjMeas Q' ∧
      (∑ j : Finset Z × Z, FilterIteration.queryWeight μ j * dsq X (grp ev P' j.2) (B j.2)) ≤
        256 * (1 + K₁) * δ ∧
      dsq X P' Q' ≤ 256 * (1 + K₁) * δ ∧
      wholeBlockLoss μ E loc ev X Q' ≤ 256 * (1 + K₁) * δ := by
  have hA : ∀ j : Finset Z × Z, IsPOVM (grp loc (E j.1) j.2) :=
    fun j => Merge.group_isPOVM (fun x g => loc g x) (hE j.1) j.2
  obtain ⟨P', Q', hP', hQ', h1, h2, h3⟩ := finalize_pointwise (FilterIteration.queryWeight μ)
    (FilterIteration.query_nonneg hμ) (FilterIteration.query_sum hμ) Prod.snd hA hB ev hX hX1 hQ
    hδ hAB hr (eval_separated hμ ev hev hχ0 hχ hglobal)
  exact ⟨P', Q', hP', hQ', h1, h2, (whole_block_le hμ hE loc ev hχ hlegal hX.isHermitian
    (ResidualBoost.projMeas_isPOVM hQ')).trans h3⟩

end WholeBlock

end Papers.LowTotalDegree.BlockRounding
