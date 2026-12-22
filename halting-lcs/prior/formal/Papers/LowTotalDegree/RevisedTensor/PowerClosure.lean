module

public import Papers.LowTotalDegree.Closing
import Mathlib.Tactic

/-! The single-power numerical argument of Section 5. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Real

/-- The small-loss cutoff for partial table prediction, and half its response floor. -/
noncomputable abbrev cutoff : ℝ := 1 / (32 * 10 ^ 40)

/-- The exact table-prediction constant used in the revision. -/
noncomputable abbrev tableConstant : ℝ := 3232 * 10 ^ 40

theorem exp_neg_hundred_lt_cutoff : exp (-100) < cutoff := by
  have hbase : (21 / 20 : ℝ) ≤ exp (1 / 20) := by
    have := add_one_le_exp (1 / 20 : ℝ)
    linarith
  have he : (53 / 20 : ℝ) ≤ exp 1 := by
    calc
      _ ≤ (21 / 20 : ℝ) ^ (20 : ℕ) := by norm_num
      _ ≤ exp (1 / 20) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) hbase 20
      _ = exp 1 := by rw [← exp_nat_mul]; norm_num
  have he100 : (53 / 20 : ℝ) ^ (100 : ℕ) ≤ exp 100 := by
    calc
      _ ≤ exp 1 ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) he 100
      _ = exp 100 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num [cutoff])]
  norm_num only [cutoff, one_div, inv_inv]
  have hbig := (show (32 * 10 ^ 40 : ℝ) < (53 / 20 : ℝ) ^ (100 : ℕ) by norm_num).trans_le he100
  norm_num at hbig
  exact hbig

/-- Using the threshold implication proved from partial predictions on powers and the exact
separate-label product optimum, select one power to bound the one-copy error. -/
theorem error_le_of_power_threshold {t δ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hthreshold : ∀ k : ℕ, 0 < k →
      1 - (1 - δ) ^ k ≤ cutoff → cutoff ≤ (1 - t) ^ k) : t ≤ tableConstant * δ := by
  rcases ht0.eq_or_lt with rfl | ht
  · have hc : 0 ≤ tableConstant := by norm_num [tableConstant]
    exact mul_nonneg hc hδ0
  let k := ⌈100 / t⌉₊
  have hx : 0 ≤ 100 / t := by positivity
  have hk₁ : 100 / t ≤ (k : ℝ) := Nat.le_ceil _
  have hkt : 100 ≤ (k : ℝ) * t := (div_le_iff₀ ht).mp hk₁
  have hk₀ : 0 < k := by
    by_contra! hn
    have hz : k = 0 := Nat.eq_zero_of_le_zero hn
    norm_num [hz] at hkt
  have hk₂ : (k : ℝ) * t ≤ 101 := by
    have hh : (k : ℝ) < 100 / t + 1 := Nat.ceil_lt_add_one hx
    have hh' := (lt_div_iff₀ ht).mp (show (k : ℝ) - 1 < 100 / t by linarith)
    nlinarith
  have hs : (1 - t) ^ k ≤ exp (-100) := by
    calc
      _ ≤ exp (-t) ^ k := pow_le_pow_left₀ (by linarith)
        (by have := add_one_le_exp (-t); linarith) k
      _ = exp (-((k : ℝ) * t)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ exp (-100) := exp_le_exp.mpr (by linarith)
  have hΔ : cutoff < 1 - (1 - δ) ^ k := by
    by_contra! h
    exact (not_lt_of_ge (hthreshold k hk₀ h)) (hs.trans_lt exp_neg_hundred_lt_cutoff)
  have hlin : cutoff ≤ (k : ℝ) * δ := by
    have hb := one_sub_pow_le (x := 1 - δ) (by linarith) (by linarith) k
    exact hΔ.le.trans (by convert hb using 1; ring)
  have hkδt := mul_le_mul_of_nonneg_right hlin ht.le
  have hktδ := mul_le_mul_of_nonneg_right hk₂ hδ0
  have hm : cutoff * t ≤ 101 * δ := by
    calc
      _ ≤ ((k : ℝ) * δ) * t := hkδt
      _ = ((k : ℝ) * t) * δ := by ring
      _ ≤ _ := hktδ
  have hcancel : (32 * 10 ^ 40 : ℝ) * cutoff = 1 := by norm_num [cutoff]
  calc
    t = (32 * 10 ^ 40 : ℝ) * (cutoff * t) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (32 * 10 ^ 40 : ℝ) * (101 * δ) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = tableConstant * δ := by unfold tableConstant; ring

end Papers.LowTotalDegree.RevisedTensor
