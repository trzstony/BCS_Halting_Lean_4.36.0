module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact arithmetic for the dyadic Reed--Solomon robustness recurrence. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

theorem dyadic_padding (m : ℕ) (hm : 1 < m) :
    m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2 * m := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hm
  have hb := Nat.pow_pred_clog_lt_self 2 hm
  have hc := Nat.le_pow_clog (by decide : 1 < 2) m
  refine ⟨hc, ?_⟩
  calc
    2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    _ ≤ 2 * m := Nat.mul_le_mul_left _ hb.le

theorem hyperplane_factor_thirteen (m k : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hSmall : 64 * (m : ℝ) * α ≤ 1) (hPad : k ≤ 2 * m) :
    0 < (1 - α) ^ k ∧ 12 / (1 - α) ^ k ≤ 13 := by
  have hk : (k : ℝ) ≤ 2 * m := by exact_mod_cast hPad
  have hkα : (k : ℝ) * α ≤ 1 / 32 := by
    have hk' := mul_le_mul_of_nonneg_right hk hα
    linarith only [hk', hSmall]
  by_cases hk₀ : k = 0
  · subst k
    norm_num
  · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
    have hα' : α ≤ 1 / 32 :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hα : α ≤ (k : ℝ) * α).trans hkα
    have hBern := one_add_mul_le_pow (a := -α) (by linarith : (-2 : ℝ) ≤ -α) k
    have hBern' : 1 - (k : ℝ) * α ≤ (1 - α) ^ k := by
      simpa only [sub_eq_add_neg, mul_neg] using hBern
    have hBase : (31 : ℝ) / 32 ≤ (1 - α) ^ k := by
      linarith only [hBern', hkα]
    have hp : 0 < (1 - α) ^ k := (by norm_num : (0 : ℝ) < 31 / 32).trans_le hBase
    exact ⟨hp, (div_le_iff₀ hp).2 (by linarith only [hBase])⟩

theorem dyadic_recurrence_bound (m : ℕ) (hm : 1 < m) :
    32 * 169 ^ (Nat.clog 2 m - 1) ≤ 32 * m ^ 8 := by
  have h := Nat.pow_pred_clog_lt_self 2 hm
  apply Nat.mul_le_mul_left
  calc
    169 ^ (Nat.clog 2 m - 1) ≤ (2 ^ 8) ^ (Nat.clog 2 m - 1) :=
      Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ (Nat.clog 2 m - 1)) ^ 8 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ m ^ 8 := Nat.pow_le_pow_left h.le _

end Papers.LowTotalDegree.Grid
