module

public import Papers.LowTotalDegree.BCSHalting.CVYDepth
import Mathlib.Tactic

/-! Explicit resource bounds for the CVY terminal law, expressed using
a polynomial bound for the original generator/relator count. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullResourceGrowth

theorem clog_le_of_poly (m k a : ℕ) (hm : m ≤ (k + 1) ^ a) :
    Nat.clog 2 (8 * m) ≤ 3 + a * Nat.clog 2 (k + 1) := by
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 8 * (k + 1) ^ a := Nat.mul_le_mul_left _ hm
    _ ≤ 8 * (2 ^ Nat.clog 2 (k + 1)) ^ a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = _ := by rw [pow_add, ← pow_mul, Nat.mul_comm a]; rfl

theorem logarithmic_length (m k a K L : ℕ) (hm : m ≤ (k + 1) ^ a) :
    max 2 (4 * L * CVY.terminalDepth K m) ≤
      2 + (4 * L * K) * (3 + a * Nat.clog 2 (k + 1)) := by
  apply max_le
  · exact Nat.le_add_right _ _
  · unfold CVY.terminalDepth
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (clog_le_of_poly m k a hm)).trans (Nat.le_add_left _ _)

theorem polynomial_size (m r k a b : ℕ) (hk : 0 < k) (h : m + r ≤ (k + 1) ^ a) :
    m + (m + 2 * (m + r) * (16 * m) ^ b) ≤ (k + 1) ^ (a + 2 + (a + 4) * b) := by
  let x := k + 1
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hm : m ≤ x ^ a := (Nat.le_add_right _ _).trans h
  have hp : 1 ≤ x ^ ((a + 4) * b) := Nat.one_le_pow _ _ (by omega)
  have h16 : 16 ≤ x ^ 4 := by
    change 2 ^ 4 ≤ x ^ 4
    exact Nat.pow_le_pow_left hx _
  have hw : 16 * m ≤ x ^ (a + 4) := by
    rw [pow_add, Nat.mul_comm (x ^ a)]
    exact Nat.mul_le_mul h16 hm
  have hP : (16 * m) ^ b ≤ x ^ ((a + 4) * b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hw _
  have hB : (m + r) * (16 * m) ^ b ≤ x ^ (a + (a + 4) * b) := by
    rw [pow_add]
    exact Nat.mul_le_mul h hP
  have hA : m ≤ x ^ (a + (a + 4) * b) := by
    rw [pow_add]
    exact hm.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (x ^ a) hp)
  let y := x ^ (a + (a + 4) * b)
  have hsum : m + (m + 2 * (m + r) * (16 * m) ^ b) ≤ 4 * y := by
    change m ≤ y at hA
    change (m + r) * (16 * m) ^ b ≤ y at hB
    rw [Nat.mul_assoc]
    omega
  calc
    _ ≤ 4 * y := hsum
    _ ≤ x ^ 2 * y := Nat.mul_le_mul_right _ (show 2 ^ 2 ≤ x ^ 2 from Nat.pow_le_pow_left hx 2)
    _ = _ := by
      dsimp only [y, x]
      rw [← pow_add]
      congr 1
      omega

end Papers.LowTotalDegree.BCSHalting.CVYFullResourceGrowth
