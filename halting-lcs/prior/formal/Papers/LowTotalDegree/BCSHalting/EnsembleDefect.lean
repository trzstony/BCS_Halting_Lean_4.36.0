module

public import Papers.LowTotalDegree.BCSHalting.AbstentionOverlap
public import Papers.LowTotalDegree.RevisedTensor.ResidualDefect
public import Papers.LowTotalDegree.Merge
import Mathlib.Tactic

/-! The non-abstaining ensemble induces a complete measurement on its own
coefficient matrix, and its prediction error bounds the defect by twice its
cost. The support-sandwich lemmas follow the earlier ResidualBoost file. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor PGM
open scoped ComplexOrder MatrixOrder

variable {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L]
set_option linter.unusedDecidableInType false in
omit [Fintype L] in
private lemma sqrt_cfc {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc]

set_option linter.unusedDecidableInType false in
omit [Fintype L] in
lemma sqrt_mul_support_inverse {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * cfc fR M = cfc fP M := by
  rw [sqrt_cfc hM, cfc_mul']
  refine cfc_eqOn hM fun t ht => ?_
  unfold fR fP
  split_ifs with h0
  · simp
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm h0))).ne'

set_option linter.unusedDecidableInType false in
omit [Fintype L] in
private lemma sqrt_mul_kernel {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M * (1 - cfc fP M) = 0 := by
  rw [sqrt_cfc hM, Matrix.mul_sub, Matrix.mul_one, cfc_mul', sub_eq_zero]
  refine cfc_eqOn hM fun t _ => ?_
  by_cases h0 : t = 0 <;> simp [fP, h0]

set_option linter.unusedDecidableInType false in
theorem ensemble_pgm_sandwich {σ : L → Matrix n n ℂ} (hσ : ∀ P, (σ P).PosSemidef)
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


theorem realize_ensemble [Nonempty L] (σ : L → Matrix n n ℂ) (hσ : ∀ l, (σ l).PosSemidef) :
    let Y := CFC.sqrt (∑ l, σ l)
    ∃ P : L → Matrix n n ℂ, Comparison.IsPOVM P ∧ ∀ l, Y * P l * Y = σ l := by
  classical
  let l₀ : L := Classical.choice inferInstance
  let c (l : L) : ℝ := if l = l₀ then 1 else 0
  have hc (l : L) : 0 ≤ c l := by simp only [c]; split <;> norm_num
  have hc₁ : ∑ l, c l = 1 := by simp [c]
  exact ⟨PGM.pgm σ c, PGM.pgm_isPOVM hσ hc hc₁, ensemble_pgm_sandwich hσ c⟩

variable {Q A : Type*} [Fintype Q] [Fintype A] [Nonempty A]

omit [Fintype L] in
open scoped Classical in
theorem ensemble_cost_controls_defect (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp₁ : ∑ x, p x = 1) (M : Q → A → Matrix n n ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : (Q → A) → Matrix n n ℂ) (hW : ∀ g, (W g).PosSemidef) :
    blockDefect p M (CFC.sqrt (∑ g, W g)) ≤
      2 * ∑ g : Q → A, (abstainingCosts p M (some g) * W g).trace.re := by
  let Y := CFC.sqrt (∑ g, W g)
  obtain ⟨P, hP, hr⟩ := realize_ensemble W hW
  change ∀ g, Y * P g * Y = W g at hr
  let N' := Merge.group (fun x (g : Q → A) => g x) P
  have hN (x : Q) : Comparison.IsPOVM (N' x) := Merge.group_isPOVM _ hP x
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hY2 : Y * Y = ∑ g, W g := CFC.sqrt_mul_sqrt_self _ (PGM.omega_psd hW).nonneg
  have h := blockDefect_le_original_loss p hp hp₁ hY M N' hM hN
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hscore (x : Q) :
      Comparison.dsq Y (M x) (N' x) =
        ∑ g, ((1 - M x (g x)) * W g).trace.re := by
    change (Y * Y).trace.re - ∑ a, (M x a * Y * N' x a * Y).trace.re = _
    simp only [hY2, Matrix.trace_sum, Complex.re_sum, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
    congr 1
    simp only [N', Merge.group, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    calc
      _ = ∑ a, ∑ g ∈ univ.filter (fun g : Q → A => g x = a),
          (M x (g x) * W g).trace.re := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun g hg => ?_
        have he : g x = a := (mem_filter.mp hg).2
        rw [he, ← hr g]
        simp only [Matrix.mul_assoc]
      _ = _ :=
        Finset.sum_fiberwise univ (fun g : Q → A => g x) (fun g => (M x (g x) * W g).trace.re)
  have hcost (g : Q → A) :
      (abstainingCosts p M (some g) * W g).trace.re =
        ∑ x, p x * ((1 - M x (g x)) * W g).trace.re := by
    have hform : abstainingCosts p M (some g) =
        ∑ x, (p x : ℂ) • (1 - M x (g x)) := by
      change 1 - ∑ x, (p x : ℂ) • M x (g x) = _
      simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hp₁,
        Complex.ofReal_one, one_smul]
    rw [hform, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [Matrix.smul_mul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.re_ofReal_mul]
  simp only [hscore, mul_sum, hcost]
  exact Finset.sum_comm.le

end Papers.LowTotalDegree.BCSHalting
