module

public import Papers.LowTotalDegree.BCSHalting.CVYBitComplexity
import Mathlib.Tactic

/-! Explicit logarithmic products controlling the number of CVY questions
and the binary dimension of each answer. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

private theorem one_add_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private theorem square_le_two_pow_add (a : ℕ) : a ^ 2 ≤ 2 ^ (a + 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases ha : 3 ≤ a
    · calc
        (a + 1) ^ 2 ≤ 2 * a ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ (a + 2) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (a + 1 + 2) := by
          rw [show a + 1 + 2 = a + 2 + 1 by omega]
          exact (pow_succ' (2 : ℕ) (a + 2)).symm
    · interval_cases a <;> decide

/-- Product estimates in exactly the parameters of the manuscript. The
first controls the outer point count; the second is the Alice bit length. -/
theorem cvyBit_log_products (k : ℕ) :
    bitOuterDim k * bitFieldExponent 3200 k ≤ 33 * bitGridSide k ∧
      (bitInnerDim k + 1) * bitFieldExponent 3200 k ≤ 264 * bitGridSide k := by
  let h := bitGridSide k
  let g := Nat.clog 2 h
  let m := bitOuterDim k
  let d := bitOuterDegree k
  let s := bitInnerDim k
  have hh : 4 ≤ h := bitGridSide_ge_four k
  have hm : 0 < m := bitOuterDim_pos k
  have hg : 2 ≤ g := by
    apply Nat.succ_le_of_lt
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 1 < h)
  have hph : h ≤ 2 ^ g := Nat.le_pow_clog (by decide : 1 < 2) _
  have hpn : bitPaddedCount k ≤ 2 ^ h := Nat.le_pow_clog (by decide : 1 < 2) _
  have gh : g ≤ h :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((Nat.le_succ h).trans (one_add_le_two_pow h))
  have mh : m ≤ h := (Nat.clog_le_iff_le_pow (by omega : 1 < h)).mpr
    (hpn.trans (Nat.pow_le_pow_left (by omega : 2 ≤ h) h))
  have hd : d ≤ h ^ 2 := by
    change m * (h - 1) ≤ h ^ 2
    rw [pow_two]
    exact Nat.mul_le_mul mh (Nat.sub_le _ _)
  have hds : d + 1 ≤ 2 ^ (2 * g + 1) := by
    calc
      _ ≤ 2 * h ^ 2 := by nlinarith
      _ ≤ 2 * (2 ^ g) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hph _)
      _ = _ := by
        rw [← pow_mul, mul_comm g 2]
        exact (pow_succ' (2 : ℕ) (2 * g)).symm
  have hsg : s ≤ 2 * g + 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hds
  have hb : bitOuterTestDegree k + 1 ≤ 2 ^ (3 * g + 3) := by
    change s * 2 ^ (s - 1) + 1 ≤ _
    have hp : 2 ^ (s - 1) ≤ 2 ^ (2 * g + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlast : s + 1 ≤ 2 ^ (g + 2) := by
      rw [pow_add]
      have := one_add_le_two_pow g
      omega
    calc
      _ ≤ (s + 1) * 2 ^ (2 * g + 1) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (by exact Nat.one_le_pow _ _ (by decide))
      _ ≤ 2 ^ (g + 2) * 2 ^ (2 * g + 1) := Nat.mul_le_mul_right _ hlast
      _ = _ := by rw [← pow_add, show (g + 2) + (2 * g + 1) = 3 * g + 3 by omega]
  have he : bitFieldExponent 3200 k ≤ 3 * g + 15 := by
    apply (bitFieldExponent_le_iff ..).mpr
    apply max_le
    · exact hph.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    · apply max_le
      · calc
          _ ≤ 3200 * (bitOuterTestDegree k + 1) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 2 ^ 12 * 2 ^ (3 * g + 3) := Nat.mul_le_mul (by decide) hb
          _ = _ := by rw [← pow_add, show 12 + (3 * g + 3) = 3 * g + 15 by omega]
      · calc
          _ ≤ 2 ^ 12 * 2 ^ (3 * g + 3) := Nat.mul_le_mul (by decide) hb
          _ = _ := by rw [← pow_add, show 12 + (3 * g + 3) = 3 * g + 15 by omega]
  have he' : bitFieldExponent 3200 k ≤ 11 * g := by omega
  have hhg : 2 ^ (g - 1) < h := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hmn : h ^ (m - 1) < bitPaddedCount k :=
    Nat.pow_pred_clog_lt_self h (lt_of_lt_of_le (by decide : 1 < 16) (le_max_left 16 k))
  have hmg : (g - 1) * (m - 1) < h := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left hhg.le _).trans_lt hmn).trans_le hpn
  have hmg' : m * g ≤ 3 * h := by
    have hhalf : g ≤ 2 * (g - 1) := by omega
    have hmul := Nat.mul_le_mul_left (m - 1) hhalf
    have hm' : m - 1 + 1 = m := by omega
    calc
      m * g = (m - 1 + 1) * g := congrArg (fun n => n * g) hm'.symm
      _ = (m - 1) * g + g := by rw [add_mul, one_mul]
      _ ≤ 2 * ((g - 1) * (m - 1)) + g := by
        have hmul' : (m - 1) * g ≤ 2 * ((g - 1) * (m - 1)) := by
          calc
            _ ≤ (m - 1) * (2 * (g - 1)) := hmul
            _ = _ := by ring
        omega
      _ ≤ 3 * h := by omega
  have hgg : g ^ 2 ≤ 8 * h := by
    calc
      _ ≤ 2 ^ (g + 2) := square_le_two_pow_add g
      _ = 8 * 2 ^ (g - 1) := by
        rw [show g + 2 = 3 + (g - 1) by omega, pow_add]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hhg.le
  constructor
  · calc
      m * bitFieldExponent 3200 k ≤ m * (11 * g) := Nat.mul_le_mul_left _ he'
      _ = 11 * (m * g) := by ring
      _ ≤ 11 * (3 * h) := Nat.mul_le_mul_left 11 hmg'
      _ = 33 * h := by ring
  · have hs' : s + 1 ≤ 3 * g := by omega
    calc
      (s + 1) * bitFieldExponent 3200 k ≤ (3 * g) * (11 * g) := Nat.mul_le_mul hs' he'
      _ = 33 * (g ^ 2) := by ring
      _ ≤ 33 * (8 * h) := Nat.mul_le_mul_left 33 hgg
      _ = 264 * h := by ring

end Papers.LowTotalDegree.BCSHalting.CVY
