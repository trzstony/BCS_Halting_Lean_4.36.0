module

public import Papers.LowTotalDegree.DiagonalSampling
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The conditional iid comparison inequality used twice when removing the extra
seed. The index set may be any nonempty finite question fiber. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling

variable {J K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem double_variance_identity (s : Finset J) (p : J → E) :
    (∑ i ∈ s, ∑ j ∈ s, ‖p i - p j‖ ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, ‖p i‖ ^ 2) - 2 * ‖∑ i ∈ s, p i‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

/-- Two independent uniform draws from one fiber cost at most twice their
mean-square distance to any fixed comparison vector. -/
theorem iid_fiber_variance {s : Finset J} (hs : s.Nonempty) (p : J → E) (r : E) :
    avg s (fun i => avg s (fun j => ‖p i - p j‖ ^ 2)) ≤ 2 * avg s (fun i => ‖p i - r‖ ^ 2) := by
  have h := double_variance_identity s (fun i => p i - r)
  simp only [sub_sub_sub_cancel_right] at h
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  simp only [avg, ← Finset.sum_div, div_div, h]
  rw [div_le_iff₀ (by positivity)]
  have he : 2 * ((∑ i ∈ s, ‖p i - r‖ ^ 2) / s.card) * ((s.card : ℝ) * s.card) =
      2 * (s.card : ℝ) * (∑ i ∈ s, ‖p i - r‖ ^ 2) := by field_simp
  rw [he]
  linarith [sq_nonneg ‖∑ i ∈ s, (p i - r)‖]

/-- The reference vector may itself be sampled, provided its draw is
independent of the draws of `p` inside the conditional fiber. -/
theorem iid_fiber_independent_reference {s : Finset J} {t : Finset K}
    (hs : s.Nonempty) (ht : t.Nonempty) (p : J → E) (r : K → E) :
    avg s (fun i => avg s (fun j => ‖p i - p j‖ ^ 2)) ≤
      2 * avg s (fun i => avg t (fun j => ‖p i - r j‖ ^ 2)) := by
  have h := avg_mono t fun k _ => iid_fiber_variance hs p (r k)
  rw [avg_const ht, avg_scale, avg_swap t s (fun k i => ‖p i - r k‖ ^ 2)] at h
  exact h

/-- The numerical step of the cross-seed comparison for a single component.
At separation at least 0.9, the bound is exactly `9(e+a)`. -/
theorem cross_seed_nine {Δ h e a : ℝ} (hΔ : (9 : ℝ) / 10 ≤ Δ) (hh : 0 ≤ h)
    (he : 0 ≤ e) (ha : 0 ≤ a)
    (hb : Real.sqrt (Δ * h) ≤ (1 + Real.sqrt 2) * Real.sqrt e + Real.sqrt (2 * a)) :
    h ≤ 9 * (e + a) := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hcoef : (1 + Real.sqrt 2) ^ 2 + 2 ≤ 8 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 := Real.sqrt_nonneg 2
    have h32 : Real.sqrt 2 ≤ 3 / 2 := by
      by_contra! h
      nlinarith [sq_nonneg (Real.sqrt 2 - 3 / 2)]
    nlinarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hb' : Real.sqrt (Δ * h) ≤
      (1 + Real.sqrt 2) * Real.sqrt e + Real.sqrt 2 * Real.sqrt a := by
    simpa only [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)] using hb
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
  rw [Real.sq_sqrt (mul_nonneg hΔ0 hh)] at hsq
  have hCS :
      ((1 + Real.sqrt 2) * Real.sqrt e + Real.sqrt 2 * Real.sqrt a) ^ 2 ≤
        ((1 + Real.sqrt 2) ^ 2 + 2) * (e + a) := by
    have he' := Real.sq_sqrt he
    have ha' := Real.sq_sqrt ha
    nlinarith [sq_nonneg ((1 + Real.sqrt 2) * Real.sqrt a - Real.sqrt 2 * Real.sqrt e)]
  have hbound := hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right hcoef (add_nonneg he ha)))
  have hgap := mul_le_mul_of_nonneg_right hΔ hh
  linarith

end Papers.LowTotalDegree.Tuple
