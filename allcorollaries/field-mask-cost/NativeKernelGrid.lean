import NativePointTables
import NativeKernelParameters
import Mathlib.Tactic

/-! Explicit typed bit-model enumeration of the actual Halting-LCS §3
proof-table grid F^(1+2m), with a checked public bound on the table.
This does not yet emit the per-view linear constraints or sampler weights. -/

namespace HaltingLCS.NativeFieldMasks

open Papers.LowTotalDegree.Tuple
open Turing.MultiTapeTM ComputableInPolyTime

theorem kernelN_ge (N : ℕ) : 16 ≤ kernelN N := le_max_left _ _

theorem kernelH_ge (N : ℕ) : 4 ≤ kernelH N := by
  apply Nat.succ_le_of_lt
  change 3 < Nat.clog 2 (kernelN N)
  exact (Nat.lt_clog_iff_pow_lt (by decide)).2
    (by have h := kernelN_ge N; norm_num; omega)

theorem kernelH_le (N : ℕ) : kernelH N ≤ kernelN N :=
  Nat.clog_le_of_le_pow ((Nat.lt_pow_self (by decide : 1 < 2)).le)

theorem kernelM_le (N : ℕ) : kernelM N ≤ kernelH N := by
  apply Nat.clog_le_of_le_pow
  have hh : 2 ≤ kernelH N := (by decide : 2 ≤ 4).trans (kernelH_ge N)
  exact (Nat.le_pow_clog (by decide) (kernelN N)).trans (Nat.pow_le_pow_left hh _)

theorem kernelDegree_add_one_le (N : ℕ) :
    kernelDegree N + 1 ≤ 4 * (kernelH N)^2 := by
  let h := kernelH N
  let m := kernelM N
  have hm : m ≤ h := kernelM_le N
  have hh : 4 ≤ h := kernelH_ge N
  have hsub : h - 1 ≤ h := Nat.sub_le _ _
  have hprod : 3 * m * (h - 1) ≤ 3 * h * h :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) hsub
  have hsq : 2 * h ≤ h * h := Nat.mul_le_mul_right h (by omega)
  change 3 * m * (h - 1) + m + 1 + 1 ≤ 4 * h^2
  nlinarith only [hprod, hsq, hm, hh]

theorem kernelLocations_add_one_le (N : ℕ) :
    kernelLocations N + 1 ≤ 2 * (kernelH N)^2 := by
  let h := kernelH N
  let m := kernelM N
  have hm : m ≤ h := kernelM_le N
  have hh : 4 ≤ h := kernelH_ge N
  have hprod : m * (h + 1) ≤ h * (h + 1) := Nat.mul_le_mul_right _ hm
  have hsq : 4 * h ≤ h * h := Nat.mul_le_mul_right h hh
  change m * (h + 1) + 4 + 1 ≤ 2 * h^2
  nlinarith only [hprod, hsq, hh]

theorem kernelTarget_le (N : ℕ) : kernelTarget N ≤ 384 * (kernelH N)^5 := by
  let h := kernelH N
  let m := kernelM N
  have hh : 4 ≤ h := kernelH_ge N
  have hm : 2 * m + 2 ≤ 3 * h := by have hp := kernelM_le N; change m ≤ h at hp; omega
  have hd := kernelDegree_add_one_le N
  have hl := kernelLocations_add_one_le N
  change max (8 * (kernelLocations N + 1) * (kernelDegree N + 1))
    (8 * (2 * m + 2) * (kernelDegree N + 1)^2) ≤ 384 * h^5
  apply max_le
  · calc
      _ ≤ 8 * (2 * h^2) * (4 * h^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hl) hd
      _ = 64 * h^4 := by ring
      _ ≤ 64 * h^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · calc
      _ ≤ 8 * (3 * h) * (4 * h^2)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hm) (Nat.pow_le_pow_left hd 2)
      _ = _ := by ring

theorem kernelOrder_le (N : ℕ) : fieldOrder (kernelTarget N) ≤ (kernelH N)^10 := by
  let h := kernelH N
  have hh : 4 ≤ h := kernelH_ge N
  have hp : 768 ≤ h^5 := (by decide : 768 ≤ 4^5).trans (Nat.pow_le_pow_left hh 5)
  have ht : max 2 (kernelTarget N) ≤ 384 * h^5 := max_le (by omega) (kernelTarget_le N)
  calc
    fieldOrder (kernelTarget N) ≤ 2 * max 2 (kernelTarget N) := (order_lt_double _).le
    _ ≤ 2 * (384 * h^5) := Nat.mul_le_mul_left _ ht
    _ = 768 * h^5 := by ring
    _ ≤ h^5 * h^5 := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

theorem kernelHeightPower_le (N : ℕ) : (kernelH N)^(kernelM N) ≤ (kernelN N)^2 := by
  let h := kernelH N
  let m := kernelM N
  let n := kernelN N
  have hn : 16 ≤ n := kernelN_ge N
  have hh : 4 ≤ h := kernelH_ge N
  have hm : 0 < m := Nat.clog_pos (by omega) (by omega)
  have mp : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hm
  have hpow : h^m.pred < n := Nat.pow_pred_clog_lt_self _ (by omega)
  calc
    h^m = h^(m.pred+1) := congrArg (h ^ ·) mp.symm
    _ = h^m.pred * h := Nat.pow_succ _ _
    _ ≤ n * h := Nat.mul_le_mul_right _ hpow.le
    _ ≤ n * n := Nat.mul_le_mul_left _ (kernelH_le N)
    _ = n^2 := by ring

theorem kernel_grid_card_le (N : ℕ) :
    fieldOrder (kernelTarget N) ^ (1 + 2 * kernelM N) ≤ (kernelN N)^50 := by
  let h := kernelH N
  let m := kernelM N
  let n := kernelN N
  have hm : h^m ≤ n^2 := kernelHeightPower_le N
  have hh : h ≤ n := kernelH_le N
  have hgrid : h^(1 + 2 * m) ≤ n^5 := by
    calc
      h^(1 + 2 * m) = h * (h^m)^2 := by
        rw [Nat.pow_add, Nat.pow_one, ← Nat.pow_mul, Nat.mul_comm 2 m]
      _ ≤ n * (n^2)^2 := Nat.mul_le_mul hh (Nat.pow_le_pow_left hm 2)
      _ = n^5 := by ring
  calc
    _ ≤ (h^10)^(1 + 2 * m) := Nat.pow_le_pow_left (kernelOrder_le N) _
    _ = (h^(1 + 2 * m))^10 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 10]
    _ ≤ (n^5)^10 := Nat.pow_le_pow_left hgrid _
    _ = _ := by ring

def kernelGridInput (N : ℕ) : PointInput :=
  ((kernelN N)^50, fieldWidth (kernelTarget N), 1 + 2 * kernelM N)

def kernelGrid (N : ℕ) : List (List (List Bool)) := pointTable (kernelGridInput N)

private theorem unaryFixedPower_polytime (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n^k) encUnary encUnary := by
  induction k with
  | zero => exact const 1
  | succ k ih => simpa only [pow_succ] using unary_mul' ih id'

theorem kernelGrid_polytime :
    ComputableInPolyTime kernelGrid encUnary (encList (encList encBits)) := by
  have hb := (unaryFixedPower_polytime 50).comp kernelN_polytime
  have he := fieldWidth_polytime.comp kernelTarget_polytime
  have hn := unary_add' (const 1) (unary_mul' (const 2) kernelM_polytime)
  exact pointTable_polytime.comp (hb.prod (he.prod hn))

theorem kernelGrid_exact (N : ℕ) :
    kernelGrid N =
      (Cslib.BitString.enumList (fieldWidth (kernelTarget N) * (1 + 2 * kernelM N))).map
        (splitFields (fieldWidth (kernelTarget N)) (1 + 2 * kernelM N)) := by
  apply pointTable_exact
  rw [Nat.pow_mul]
  change fieldOrder (kernelTarget N) ^ (1 + 2 * kernelM N) ≤ _
  apply (kernel_grid_card_le N).trans
  unfold nativeLayoutFieldBudget
  omega

theorem kernelGrid_length (N : ℕ) :
    (kernelGrid N).length = fieldOrder (kernelTarget N) ^ (1 + 2 * kernelM N) := by
  rw [kernelGrid_exact, List.length_map, Cslib.BitString.length_enumList, Nat.pow_mul]
  rfl

end HaltingLCS.NativeFieldMasks

#print axioms HaltingLCS.NativeFieldMasks.kernel_grid_card_le
#print axioms HaltingLCS.NativeFieldMasks.kernelGrid_polytime
#print axioms HaltingLCS.NativeFieldMasks.kernelGrid_exact
#print axioms HaltingLCS.NativeFieldMasks.kernelGrid_length
