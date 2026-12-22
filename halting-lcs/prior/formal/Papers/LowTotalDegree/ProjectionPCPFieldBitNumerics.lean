module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Integer resource inequalities for the projection small-field
parameters. These avoid an asymptotic assumption about the rounded logs. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNumerics

theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow n.lt_two_pow_self.le

theorem two_pow_clog_le_twice {n : ℕ} (hn : 1 < n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hp := Nat.pow_pred_clog_lt_self 2 hn
  have hpos := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
  calc
    2 ^ Nat.clog 2 n = 2 ^ ((Nat.clog 2 n).pred + 1) := congrArg (2 ^ ·) he
    _ ≤ 2 * n := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hp.le

theorem sq_le_two_pow_add_two (j : ℕ) : j ^ 2 ≤ 2 ^ (j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases hj : 3 ≤ j
    · calc
        (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith [Nat.mul_le_mul_left j hj]
        _ ≤ 2 * 2 ^ (j + 2) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (j + 1 + 2) := by rw [← pow_succ', show j + 2 + 1 = j + 1 + 2 by omega]
    · interval_cases j <;> decide

theorem square_clog_le {h : ℕ} (hh : 1 < h) : Nat.clog 2 h ^ 2 ≤ 8 * h := by
  calc
    _ ≤ 2 ^ (Nat.clog 2 h + 2) := sq_le_two_pow_add_two _
    _ = 4 * 2 ^ Nat.clog 2 h := by rw [pow_add, mul_comm]; rfl
    _ ≤ 8 * h := by
      have hp := Nat.mul_le_mul_left 4 (two_pow_clog_le_twice hh)
      omega

theorem grid_power_polynomial {n q b : ℕ} (hn : 2 < n)
    (hq : q ≤ (Nat.clog 2 n) ^ b) :
    q ^ Nat.clog (Nat.clog 2 n) n ≤ n ^ (2 * b) := by
  let h := Nat.clog 2 n
  let m := Nat.clog h n
  have hh : 1 < h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
  have hm : 0 < m := Nat.clog_pos hh (by omega)
  have he : h ^ m ≤ n ^ 2 := by
    have hpre := (Nat.pow_pred_clog_lt_self h (by omega : 1 < n)).le
    change h ^ m.pred ≤ n at hpre
    have hp : h ^ m = h ^ m.pred * h := by
      rw [← pow_succ]
      exact congrArg (h ^ ·) (Nat.succ_pred_eq_of_pos hm).symm
    rw [hp, pow_two]
    exact Nat.mul_le_mul hpre (clog_two_le n)
  calc
    q ^ m ≤ (h ^ b) ^ m := Nat.pow_le_pow_left hq _
    _ = (h ^ m) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b m]
    _ ≤ (n ^ 2) ^ b := Nat.pow_le_pow_left he _
    _ = _ := (pow_mul _ _ _).symm

theorem inner_power_polynomial {n q b s : ℕ} (hn : 2 < n)
    (hq : q ≤ (Nat.clog 2 n) ^ b) (hs : s ≤ 4 * Nat.clog 2 (Nat.clog 2 n)) :
    q ^ s ≤ n ^ (64 * b) := by
  let h := Nat.clog 2 n
  let L := Nat.clog 2 h
  have hh : 1 < h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
  have hhL : h ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hL := square_clog_le hh
  change L ^ 2 ≤ 8 * h at hL
  have hExp : L * (b * (4 * L)) ≤ h * (32 * b) := by
    have hb := Nat.mul_le_mul_left (4 * b) hL
    nlinarith only [hb]
  calc
    q ^ s ≤ ((2 ^ L) ^ b) ^ s :=
      Nat.pow_le_pow_left (hq.trans (Nat.pow_le_pow_left hhL b)) _
    _ ≤ ((2 ^ L) ^ b) ^ (4 * L) := Nat.pow_le_pow_right (by positivity) hs
    _ = 2 ^ (L * (b * (4 * L))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ 2 ^ (h * (32 * b)) := Nat.pow_le_pow_right (by decide) hExp
    _ = (2 ^ h) ^ (32 * b) := pow_mul _ _ _
    _ ≤ (n ^ 2) ^ (32 * b) := Nat.pow_le_pow_left
      ((two_pow_clog_le_twice (show 1 < n by omega)).trans (by rw [pow_two]; nlinarith)) _
    _ = n ^ (64 * b) := by rw [← pow_mul]; congr 1; omega

theorem chosen_s_le {n : ℕ} (hn : 2 < n) :
    let h := Nat.clog 2 n
    let m := Nat.clog h n
    let d := m * (h - 1)
    Nat.clog 2 (3 * d + 1) ≤ 4 * Nat.clog 2 h := by
  let h := Nat.clog 2 n
  let m := Nat.clog h n
  let L := Nat.clog 2 h
  have hh : 1 < h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
  have hm : m ≤ h := Nat.clog_le_of_le_pow
    ((Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_left hh h))
  have hd : m * (h - 1) ≤ h ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hm (Nat.sub_le _ _)
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 4 * h ^ 2 := by nlinarith only [hd, Nat.mul_le_mul hh hh]
    _ ≤ h ^ 4 := by nlinarith only [Nat.mul_le_mul hh hh]
    _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul, mul_comm]

end Papers.LowTotalDegree.ProjectionPCPFieldBitNumerics

