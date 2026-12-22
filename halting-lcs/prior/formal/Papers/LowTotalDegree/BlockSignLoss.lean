module

public import Papers.LowTotalDegree.TracialSignDecoding
public import Papers.LowTotalDegree.GeneralFirstEstimate
public import Papers.LowTotalDegree.FilterIteration
import Mathlib.Tactic

/-! Exact conversion from block symbol disagreement to the weighted signed experiment. -/

@[expose] public section

namespace Papers.LowTotalDegree.GeneralFirstEstimate

open Matrix Finset TracialSignDecoding
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {n C T G : Type*} [Fintype n] [DecidableEq n] [Fintype C] [DecidableEq C]
    [Fintype T] [Fintype G]

/-- The signed sum of a finite outcome POVM. -/
noncomputable def observe (M : G → Matrix n n ℂ) (tag : G → Bool) : Matrix n n ℂ :=
  ∑ a, (signed (tag a) : ℂ) • M a

lemma observe_bounds {M : G → Matrix n n ℂ} (hM : Comparison.IsPOVM M) (s : G → Bool) :
    (1 - observe M s).PosSemidef ∧ (1 + observe M s).PosSemidef := by
  unfold observe
  rw [← hM.2, ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · refine posSemidef_sum _ fun a _ => ?_
    have hc : (0 : ℂ) ≤ 1 - (signed (s a) : ℂ) := by
      cases s a <;> norm_num [signed, Complex.nonneg_iff]
    simpa only [sub_smul, one_smul] using (hM.1 a).smul hc
  · refine posSemidef_sum _ fun a _ => ?_
    have hc : (0 : ℂ) ≤ 1 + (signed (s a) : ℂ) := by
      cases s a <;> norm_num [signed, Complex.nonneg_iff]
    simpa only [add_smul, one_smul] using (hM.1 a).smul hc

lemma observe_group {Q : Type*} (ev : Q → G → C) (M : G → Matrix n n ℂ) (q : Q)
    (s : C → Bool) :
    observe (Merge.group ev M q) s = observe M (fun a => s (ev q a)) := by
  unfold observe Merge.group
  simp only [Finset.smul_sum]
  rw [← sum_fiberwise univ (ev q) (fun a => (signed (s (ev q a)) : ℂ) • M a)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun g hg => ?_
  rw [(mem_filter.mp hg).2]

lemma compress_observe {m : Type*} (V : Matrix n m ℂ) (M : G → Matrix n n ℂ)
    (s : G → Bool) :
    compress V (observe M s) = observe (fun a => compress V (M a)) s := by
  simp only [compress, observe, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma signed_trace_mean (ρ : T → ℝ) (s : C → T → Bool)
    (ho : ∀ a b, ∑ σ, ρ σ * (signed (s a σ) * signed (s b σ)) = if a = b then 1 else 0)
    (X : Matrix n n ℂ) (M N : C → Matrix n n ℂ) :
    ∑ σ, ρ σ * (observe M (fun a => s a σ) * X *
      observe N (fun a => s a σ) * X).trace.re =
        ∑ a, (M a * X * N a * X).trace.re := by
  have hp (σ : T) :
      (observe M (fun a => s a σ) * X * observe N (fun a => s a σ) * X).trace.re =
        ∑ a, ∑ b, (signed (s a σ) * signed (s b σ)) * (M a * X * N b * X).trace.re := by
    simp only [observe, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      trace_sum, trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp only [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have hx (b : C) : (∑ σ, ρ σ * ((signed (s a σ) * signed (s b σ)) *
      (M a * X * N b * X).trace.re)) =
        if a = b then (M a * X * N b * X).trace.re else 0 := by
    calc
      _ = (∑ σ, ρ σ * (signed (s a σ) * signed (s b σ))) *
          (M a * X * N b * X).trace.re := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun σ _ => by ring
      _ = _ := by rw [ho]; split_ifs <;> simp
  simp only [hx, sum_ite_eq, mem_univ, ite_true]

lemma signed_loss_mean (ρ : T → ℝ) (hs : ∑ σ, ρ σ = 1) (s : C → T → Bool)
    (ho : ∀ a b, ∑ σ, ρ σ * (signed (s a σ) * signed (s b σ)) = if a = b then 1 else 0)
    {X : Matrix n n ℂ} (hX1 : (X * X).trace.re = 1) (M N : C → Matrix n n ℂ) :
    ∑ σ, ρ σ * ((1 - (observe M (fun a => s a σ) * X *
      observe N (fun a => s a σ) * X).trace.re) / 2) =
        Comparison.dsq X M N / 2 := by
  simp only [← mul_div_assoc, mul_sub, mul_one, ← Finset.sum_div, sum_sub_distrib, hs,
    signed_trace_mean ρ s ho, Comparison.dsq, hX1]

lemma dsq_le_trace {X : Matrix n n ℂ} (hX : X.PosSemidef) {A B : C → Matrix n n ℂ}
    (hA : Comparison.IsPOVM A) (hB : Comparison.IsPOVM B) :
    Comparison.dsq X A B ≤ (X * X).trace.re := by
  apply sub_le_self
  refine sum_nonneg fun a _ => ?_
  have h := (hB.1 a).mul_mul_conjTranspose_same X
  rw [hX.isHermitian.eq] at h
  simpa only [Matrix.mul_assoc] using Comparison.re_trace_mul_nonneg (hA.1 a) h

lemma eV_eq_eX {I L Z : Type*} [Fintype I] [Fintype L]
    {X : Matrix n n ℂ} (w : I → ℝ) (z : I → Z) (A : I → C → Matrix n n ℂ)
    (ev : L → Z → C) {F : L → Matrix n n ℂ} (hF : Comparison.IsPOVM F) :
    Merge.eV w A (fun i l => ev l (z i)) X F = Filter.eX w z A ev X F := by
  unfold Merge.eV Filter.eX
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have hm : (X * X).trace.re = ∑ l, (X * F l * X).trace.re := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hF.2, Matrix.mul_one]
  simp only [Comparison.dsq, Merge.group, Matrix.sub_mul, Matrix.one_mul, trace_sub,
    Complex.sub_re, hm]
  rw [sum_sub_distrib]
  simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  rw [← sum_fiberwise univ (fun l => ev l (z i))
    (fun l => (A i (ev l (z i)) * X * F l * X).trace.re)]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun l hl => ?_
  rw [(mem_filter.mp hl).2]

end Papers.LowTotalDegree.GeneralFirstEstimate
