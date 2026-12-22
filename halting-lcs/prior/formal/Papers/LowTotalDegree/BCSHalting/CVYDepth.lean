module

public import Papers.LowTotalDegree.BCSHalting.CVYRecurrence
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

/-- The witness uses a fixed block of K steps per binary logarithm of
the reciprocal tolerance. K can be chosen independently of m. -/
def terminalDepth (K m : ℕ) : ℕ := K * Nat.clog 2 (8 * m)

theorem terminal_power (B : ℝ) (K m : ℕ) (hB : 2 ≤ B)
    (hK : 2 * B ≤ (K : ℝ)) (hm : 0 < m) :
    (1 - (1 - 1 / (2 * (m : ℝ))) / B) ^ terminalDepth K m ≤ 1 / (8 * (m : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB' : 0 < B := by linarith
  let γ : ℝ := 1 / (2 * (m : ℝ))
  have hg0 : 0 ≤ γ := by positivity
  have hg : γ ≤ 1 / 2 := by
    dsimp [γ]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  let x : ℝ := (1 - γ) / B
  have hx : 0 ≤ x := div_nonneg (by linarith) hB'.le
  have hx' : x ≤ 1 := (div_le_iff₀ hB').2 (by linarith)
  have hKx : 1 ≤ (K : ℝ) * x := by
    have h₁ := mul_le_mul_of_nonneg_right hK hx
    have h₂ : (2 * B) * x = 2 * (1 - γ) := by dsimp [x]; field_simp
    rw [h₂] at h₁
    linarith
  have hbern : 2 ≤ (1 + x) ^ K := by
    have h := one_add_mul_le_pow (show -2 ≤ x by linarith) K
    linarith
  have hprod : (1 - x) ^ K * (1 + x) ^ K ≤ 1 := by
    rw [← mul_pow]
    have hx₂ := sq_nonneg x
    calc
      _ ≤ (1 : ℝ) ^ K := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
        (by nlinarith) _
      _ = 1 := one_pow _
  have hhalf : (1 - x) ^ K ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hbern (pow_nonneg (sub_nonneg.mpr hx') K)
    linarith
  have hbound : (8 * (m : ℝ)) ≤ (2 : ℝ) ^ (Nat.clog 2 (8 * m)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (8 * m)
  change (1 - x) ^ (K * Nat.clog 2 (8 * m)) ≤ 1 / (8 * (m : ℝ))
  rw [pow_mul]
  calc
    _ ≤ (1 / 2 : ℝ) ^ Nat.clog 2 (8 * m) :=
      pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx') _) hhalf _
    _ ≤ _ := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) hbound

/-- Finite coefficient-one conclusion from the walk recurrence itself,
using a fixed multiple of a logarithm in the number of generators. -/
theorem mix_at_terminal_depth (e : ℕ → ℝ) (d u B : ℝ) (K m : ℕ)
    (hB : 2 ≤ B) (hK : 2 * B ≤ (K : ℝ)) (hm : 0 < m)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (he : e 0 = 0)
    (h : ∀ j, d ≤ (1 - 1 / (2 * (m : ℝ))) * e j + 1 / (2 * (m : ℝ)) * u +
      B * (e (j + 1) - e j)) :
    d ≤ (1 - 2 * (1 / (2 * (m : ℝ))) / 3) * e (terminalDepth K m) +
      4 * (1 / (2 * (m : ℝ))) / 3 * u := by
  let γ : ℝ := 1 / (2 * (m : ℝ))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg0 : 0 ≤ γ := by positivity
  have hg : γ ≤ 1 / 2 := by
    dsimp [γ]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hB' : 0 < B := by linarith
  have ha : 0 ≤ 1 - (1 - γ) / B := by
    rw [sub_nonneg, div_le_iff₀ hB', one_mul]
    linarith
  have hpow := terminal_power B K m hB hK hm
  have hpow' : (1 - (1 - γ) / B) ^ terminalDepth K m ≤ γ / 4 := by
    convert hpow using 1
    dsimp [γ]
    ring
  exact terminal_mix d u γ _ _ hg0 hg hd hu (pow_nonneg ha _) hpow'
    (iterate e d u γ B (by linarith) hB' ha he h _)

/-- Any constant power-of-two branching radix gives polynomially
many tags at the chosen depth. This counts tags before merging words. -/
theorem terminal_port_count_bound (r K m : ℕ) (hm : 0 < m) :
    (2 ^ r : ℕ) ^ terminalDepth K m ≤ (16 * m) ^ (r * K) := by
  have h8 : 1 < 8 * m := by omega
  have hd : 0 < Nat.clog 2 (8 * m) := Nat.clog_pos (by decide) h8
  have hp := Nat.pow_pred_clog_lt_self 2 h8
  have hpow : 2 ^ Nat.clog 2 (8 * m) ≤ 16 * m := by
    calc
      _ = 2 ^ (Nat.clog 2 (8 * m)).pred * 2 := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hd]
        rw [pow_succ]
      _ ≤ _ := by omega
  calc
    _ = (2 ^ Nat.clog 2 (8 * m)) ^ (r * K) := by
      rw [← pow_mul, ← pow_mul, terminalDepth]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left hpow _

end Papers.LowTotalDegree.BCSHalting.CVY
