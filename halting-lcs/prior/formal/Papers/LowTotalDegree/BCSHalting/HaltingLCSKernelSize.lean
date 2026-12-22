module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelTwoLayer
public import Papers.LowTotalDegree.BCSHalting.CVYBitGrowth
import Mathlib.Tactic

/-! Quantitative bounds on the field order, table size, and actual ordered
answer widths of the two-level classical kernel-code verifier. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen

open CVY HaltingLCSCodeView
open HaltingLCSKernelCurveCorrection (Slot)

def gridLog (n : ℕ) := Nat.clog 2 (gridSide n)

theorem gridSide_ge_four (n : ℕ) : 4 ≤ gridSide n := bitGridSide_ge_four n

theorem gridLog_ge_two (n : ℕ) : 2 ≤ gridLog n := by
  apply Nat.succ_le_of_lt
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (by have := gridSide_ge_four n; omega)

theorem gridDimension_le_side (n : ℕ) : gridDimension n ≤ gridSide n := by
  apply (Nat.clog_le_iff_le_pow (gridSide_gt n)).mpr
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_left (by have := gridSide_ge_four n; omega) _)

theorem gridDimension_mul_log (n : ℕ) : gridDimension n * gridLog n ≤ 3 * gridSide n := by
  let h := gridSide n
  let m := gridDimension n
  let g := gridLog n
  have hg : 2 ≤ g := gridLog_ge_two n
  have hm : 0 < m := gridDimension_pos n
  have gh : g ≤ h := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact (show h ≤ 2 ^ h by exact Nat.le_of_lt Nat.lt_two_pow_self)
  have hhg : 2 ^ (g - 1) < h := Nat.pow_pred_clog_lt_self 2 (gridSide_gt n)
  have hmn : h ^ (m - 1) < scale n := Nat.pow_pred_clog_lt_self h (scale_gt n)
  have hmg : (g - 1) * (m - 1) < h := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left hhg.le _).trans_lt hmn).trans_le
      (Nat.le_pow_clog (by decide : 1 < 2) _)
  have hh : g ≤ 2 * (g - 1) := by omega
  calc
    m * g = (m - 1 + 1) * g := congrArg (fun t => t * g) (by omega)
    _ = (m - 1) * g + g := by ring
    _ ≤ (m - 1) * (2 * (g - 1)) + g := Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _
    _ = 2 * ((g - 1) * (m - 1)) + g := by ring
    _ ≤ 3 * h := by omega

theorem qMin_le_side_power (n : ℕ) : qMin n ≤ 1024 * gridSide n ^ 5 := by
  let h := gridSide n
  let m := gridDimension n
  have hh : 4 ≤ h := gridSide_ge_four n
  have hm : m ≤ h := gridDimension_le_side n
  have hmul : m * (h - 1) ≤ h ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hm (Nat.sub_le ..)
  have hmul' : m * (h + 1) ≤ h * (h + 1) := Nat.mul_le_mul_right _ hm
  have hd : honestDegree h m + 1 ≤ 5 * h ^ 2 := by
    unfold honestDegree
    rw [show 3 * m * (h - 1) = 3 * (m * (h - 1)) by ring]
    nlinarith
  have hL : shapeBound h m + 1 ≤ 3 * h ^ 2 := by
    unfold shapeBound
    nlinarith
  have he : 2 * m + 2 ≤ 3 * h := by omega
  have h0 : h ^ 4 ≤ h ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  change fieldThreshold h m ≤ _
  unfold fieldThreshold
  apply max_le
  · calc
      _ ≤ 8 * (3 * h ^ 2) * (5 * h ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hd
      _ = 120 * h ^ 4 := by ring
      _ ≤ 1024 * h ^ 5 := Nat.mul_le_mul (by decide) h0
  · calc
      _ = 8 * (2 * m + 2) * (honestDegree h m + 1) ^ 2 := by ring
      _ ≤ 8 * (3 * h) * (5 * h ^ 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (Nat.pow_le_pow_left hd _)
      _ = 600 * h ^ 5 := by ring
      _ ≤ 1024 * h ^ 5 := Nat.mul_le_mul_right _ (by decide)

theorem fieldRank_upper (n : ℕ) : fieldRank n ≤ 10 + 5 * gridLog n := by
  apply (fieldRank_minimal ..).mp
  have h : gridSide n ≤ 2 ^ gridLog n := Nat.le_pow_clog (by decide : 1 < 2) _
  calc
    _ ≤ 1024 * gridSide n ^ 5 := qMin_le_side_power n
    _ ≤ 1024 * (2 ^ gridLog n) ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by change 2 ^ 10 * (2 ^ gridLog n) ^ 5 = _; rw [← pow_mul, ← pow_add, mul_comm (gridLog n) 5]

theorem fieldRank_grid (n : ℕ) : fieldRank n * gridDimension n ≤ 30 * gridSide n := by
  have he := fieldRank_upper n
  have hg := gridLog_ge_two n
  have he' : fieldRank n ≤ 10 * gridLog n := by omega
  calc
    _ ≤ (10 * gridLog n) * gridDimension n := Nat.mul_le_mul_right _ he'
    _ = 10 * (gridDimension n * gridLog n) := by ring
    _ ≤ 30 * gridSide n := by
      have ht := Nat.mul_le_mul_left 10 (gridDimension_mul_log n)
      omega

theorem fieldCard_upper (n : ℕ) : Fintype.card (Field n) ≤ 32768 * gridSide n ^ 5 := by
  let g := gridLog n
  have hp : 2 ^ (g - 1) ≤ gridSide n :=
    (Nat.pow_pred_clog_lt_self 2 (gridSide_gt n)).le
  have hg : 0 < g := by have := gridLog_ge_two n; omega
  have he : 2 ^ g ≤ 2 * gridSide n := by
    have h := Nat.mul_le_mul_left 2 hp
    rwa [← pow_succ', Nat.sub_one_add_one hg.ne'] at h
  rw [fieldCard]
  calc
    _ ≤ 2 ^ (10 + 5 * g) := Nat.pow_le_pow_right (by decide) (fieldRank_upper n)
    _ = 1024 * (2 ^ g) ^ 5 := by rw [pow_add, mul_comm 5 g, pow_mul]; rfl
    _ ≤ 1024 * (2 * gridSide n) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by ring

variable {n : ℕ} (C : Submodule Bit (Word n))

theorem width_le (r : Tests n) :
    (views C).width r ≤ 2 * Fintype.card (Field n) ^ 2 := by
  change Fintype.card (Slots (B := Field n) (concrete C).nodes (concrete C).linkNode r) ≤ _
  rcases r with l | ⟨j, w⟩ | ⟨j, w⟩
  · change Fintype.card (l.val × Field n) ≤ _
    rw [Fintype.card_prod, Fintype.card_congr (RecoveryLineExtension.parameterEquiv l).symm, pow_two]
    omega
  · change Fintype.card (Slot (B := Field n) (concrete C).nodes) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe,
      ProjectionPCPCurves.card_outside _ (concrete C).nodes.injective, pow_two]
    have hp := Nat.mul_le_mul_right (Fintype.card (Field n))
      (Nat.sub_le (Fintype.card (Field n)) (partialNodeCount (gridSide n) (gridDimension n)))
    omega
  · change Fintype.card (Slot (B := Field n) (concrete C).linkNode ⊕
      Slot (B := Field n) (concrete C).linkNode) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      ProjectionPCPCurves.card_outside _ (concrete C).link_injective, pow_two]
    have hp := Nat.mul_le_mul_right (Fintype.card (Field n))
      (Nat.sub_le (Fintype.card (Field n)) 1)
    omega

theorem width_side_bound (r : Tests n) :
    (views C).width r ≤ 2 ^ 31 * gridSide n ^ 10 := by
  calc
    _ ≤ 2 * Fintype.card (Field n) ^ 2 := width_le C r
    _ ≤ 2 * (32768 * gridSide n ^ 5) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fieldCard_upper n) _)
    _ = _ := by ring

theorem inner_gridSide_le (r : Tests n) :
    gridSide ((views C).width r) ≤ 31 + 10 * gridLog n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have h : gridSide n ≤ 2 ^ gridLog n := Nat.le_pow_clog (by decide : 1 < 2) _
  apply max_le
  · exact (show 16 ≤ 2 ^ 31 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2 ^ 31 * gridSide n ^ 10 := width_side_bound C r
      _ ≤ 2 ^ 31 * (2 ^ gridLog n) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [← pow_mul, ← pow_add, mul_comm (gridLog n) 10]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler.Chosen
