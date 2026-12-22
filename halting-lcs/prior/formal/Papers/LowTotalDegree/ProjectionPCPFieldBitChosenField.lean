module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNumerics
import Mathlib.Tactic

/-! The literal smallest power-of-two field in the short projection
reduction has polynomial ambient-space enumeration bounds. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitChosenField

open ProjectionPCPFieldBitNumerics

def base (n : ℕ) := Nat.clog 2 n
def outerDim (n : ℕ) := Nat.clog (base n) n
def outerDegree (n : ℕ) := outerDim n * (base n - 1)
def innerDim (n : ℕ) := Nat.clog 2 (3 * outerDegree n + 1)
def restrictionDegree (n : ℕ) := innerDim n * 2 ^ (innerDim n - 1)

def request (n : ℕ) :=
  max (3200 * (restrictionDegree n + 1))
    (max (6 * restrictionDegree n + 3) (8 * innerDim n + 4))

def fieldBits (n : ℕ) := Nat.clog 2 (request n)
def fieldSize (n : ℕ) := 2 ^ fieldBits n

theorem request_le_field (n : ℕ) : request n ≤ fieldSize n :=
  Nat.le_pow_clog (by decide) _

theorem field_is_least (n k : ℕ) (h : request n ≤ 2 ^ k) : fieldSize n ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

theorem base_gt_one {n : ℕ} (hn : 2 < n) : 1 < base n :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)

theorem fieldSize_le (n : ℕ) (hn : 2 < n) : fieldSize n ≤ base n ^ 25 := by
  let h := base n
  let L := Nat.clog 2 h
  let s := innerDim n
  have hh : 2 ≤ h := base_gt_one hn
  have h4 : 4 ≤ h ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hh hh
  have hs : s ≤ 4 * L := chosen_s_le hn
  have hs₃ : s ≤ h ^ 3 := by
    calc
      _ ≤ 4 * h := hs.trans (Nat.mul_le_mul_left _ (clog_two_le h))
      _ ≤ h ^ 2 * h := Nat.mul_le_mul_right h h4
      _ = _ := by rw [← pow_succ]
  have hpow : 2 ^ (s - 1) ≤ h ^ 8 := by
    calc
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans hs)
      _ = (2 ^ L) ^ 4 := by rw [← pow_mul, mul_comm 4 L]
      _ ≤ (2 * h) ^ 4 := Nat.pow_le_pow_left (two_pow_clog_le_twice hh) _
      _ ≤ (h ^ 2) ^ 4 := Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right h hh) _
      _ = _ := by rw [← pow_mul]
  let d := restrictionDegree n
  have hd : d ≤ h ^ 11 := by
    calc
      d ≤ h ^ 3 * h ^ 8 := Nat.mul_le_mul hs₃ hpow
      _ = _ := by rw [← pow_add]
  have hone (a : ℕ) : 1 ≤ h ^ a := Nat.one_le_pow _ _ (by omega)
  have hd₁ : d + 1 ≤ h ^ 12 := by
    calc
      _ ≤ h ^ 11 + h ^ 11 := Nat.add_le_add hd (hone 11)
      _ = 2 * h ^ 11 := by omega
      _ ≤ h * h ^ 11 := Nat.mul_le_mul_right _ hh
      _ = _ := by rw [← pow_succ']
  have hbig : 3200 ≤ h ^ 12 :=
    (by decide : 3200 ≤ 2 ^ 12).trans (Nat.pow_le_pow_left hh _)
  have h₁ : 3200 * (d + 1) ≤ h ^ 24 := by
    calc
      _ ≤ h ^ 12 * h ^ 12 := Nat.mul_le_mul hbig hd₁
      _ = _ := by rw [← pow_add]
  have h₂ : 6 * d + 3 ≤ h ^ 24 := by
    calc
      _ ≤ 6 * h ^ 11 + 3 * h ^ 11 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hd) (by simpa using Nat.mul_le_mul_left 3 (hone 11))
      _ = 9 * h ^ 11 := by omega
      _ ≤ h ^ 4 * h ^ 11 := Nat.mul_le_mul_right _ ((by decide : 9 ≤ 2^4).trans
        (Nat.pow_le_pow_left hh _))
      _ = h ^ 15 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : 8 * s + 4 ≤ h ^ 24 := by
    calc
      _ ≤ 8 * h ^ 3 + 4 * h ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hs₃) (by simpa using Nat.mul_le_mul_left 4 (hone 3))
      _ = 12 * h ^ 3 := by omega
      _ ≤ h ^ 4 * h ^ 3 := Nat.mul_le_mul_right _ ((by decide : 12 ≤ 2^4).trans
        (Nat.pow_le_pow_left hh _))
      _ = h ^ 7 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hb : 1 < request n := by
    have he : 3200 * (d + 1) ≤ request n := le_max_left _ _
    omega
  calc
    fieldSize n ≤ 2 * request n := two_pow_clog_le_twice hb
    _ ≤ h * h ^ 24 := Nat.mul_le_mul hh (max_le h₁ (max_le h₂ h₃))
    _ = _ := by rw [← pow_succ']

theorem chosen_outer_count (n : ℕ) (hn : 2 < n) :
    fieldSize n ^ outerDim n ≤ n ^ 50 :=
  grid_power_polynomial hn (fieldSize_le n hn)

set_option exponentiation.threshold 2048 in
-- A coarse fixed polynomial exponent suffices for the actual sampler.
theorem chosen_inner_count (n : ℕ) (hn : 2 < n) :
    fieldSize n ^ innerDim n ≤ n ^ 1600 :=
  inner_power_polynomial hn (fieldSize_le n hn) (chosen_s_le hn)

theorem outer_description_bits (n : ℕ) (hn : 2 < n) :
    fieldBits n * outerDim n ≤ 50 * base n := by
  have h : 2 ^ (fieldBits n * outerDim n) ≤ 2 ^ (50 * base n) := by
    rw [pow_mul, mul_comm 50, pow_mul]
    exact (chosen_outer_count n hn).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

set_option exponentiation.threshold 2048 in
-- Match the same coarse exponent when translating back to bit lengths.
theorem inner_description_bits (n : ℕ) (hn : 2 < n) :
    fieldBits n * innerDim n ≤ 1600 * base n := by
  have h : 2 ^ (fieldBits n * innerDim n) ≤ 2 ^ (1600 * base n) := by
    rw [pow_mul, mul_comm 1600, pow_mul]
    exact (chosen_inner_count n hn).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end Papers.LowTotalDegree.ProjectionPCPFieldBitChosenField

