module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitChosenField
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic

/-! Native construction of the manuscript's exact logarithmic layout and
selection of its binary field modulus. The input is the unary formula
size, which may be obtained by a native list length. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout

open Turing.MultiTapeTM
open ProjectionPCPFieldBitChosenField ProjectionPCPFieldBitNumerics

theorem base_polytime : ComputableInPolyTime base encUnary encUnary :=
  ComputableInPolyTime.unary_clog_const 2

def outerDimSearch (n : ℕ) : ℕ :=
  ((List.range (n + 1)).find? (fun i => decide (n ≤ base n ^ i))).getD 0

theorem outerDimSearch_eq (n : ℕ) : outerDimSearch n = outerDim n := by
  by_cases hn : 2 < n
  · have hb : 1 < base n := base_gt_one hn
    have hmin : outerDim n ≤ n := Nat.clog_le_of_le_pow
      (n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (base_gt_one hn) n))
    have h : ((List.range (n + 1)).find? (fun i => decide (n ≤ base n ^ i))) =
        some (outerDim n) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨decide_eq_true (Nat.le_pow_clog hb _), List.mem_range.mpr (by omega), ?_⟩
      intro j hj
      have hh : ¬ n ≤ base n ^ j := not_le.mpr ((Nat.lt_clog_iff_pow_lt hb).mp hj)
      simp [hh]
    simp [outerDimSearch, h]
  · interval_cases n <;> decide

theorem outerDim_polytime : ComputableInPolyTime outerDim encUnary encUnary := by
  have hp : ComputableInPolyTime (fun p : ℕ × ℕ => base p.1 ^ p.2)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.unary_to_binary.comp
        (base_polytime.comp (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.snd _ _)
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ base p.1 ^ p.2))
      (encPair encUnary encUnary) encBool := by
    have h := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hp
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)))
    refine h.of_enc_eq (fun p => ?_)
    apply congrArg encBool
    change decide (p.1 ≤ base p.1 ^ p.2) = !decide (base p.1 ^ p.2 < p.1)
    by_cases hp : p.1 ≤ base p.1 ^ p.2
    · simp [hp, not_lt_of_ge hp]
    · simp [hp, lt_of_not_ge hp]
  have hfind : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 1)).find? (fun i => decide (n ≤ base n ^ i))) encUnary
      (encOption encUnary) := ComputableInPolyTime.findWithInput (by fun_prop) ht
  exact (ComputableInPolyTime.optionGetDWithInput hfind (.const 0)).of_enc_eq
    (fun n => congrArg encUnary (outerDimSearch_eq n).symm)

theorem outerDegree_polytime : ComputableInPolyTime outerDegree encUnary encUnary := by
  unfold outerDegree
  have := base_polytime
  have := outerDim_polytime
  fun_prop

theorem innerDim_polytime : ComputableInPolyTime innerDim encUnary encUnary := by
  apply (ComputableInPolyTime.unary_clog_const 2).comp
  have := outerDegree_polytime
  fun_prop

theorem restrictionDegree_polytime :
    ComputableInPolyTime restrictionDegree encUnary encNat := by
  have h := ComputableInPolyTime.unary_to_binary.comp innerDim_polytime
  have he : ComputableInPolyTime (fun n => innerDim n - 1) encUnary encUnary := by
    have := innerDim_polytime
    fun_prop
  exact ComputableInPolyTime.binary_mul.comp
    (h.prod (ComputableInPolyTime.binary_two_pow.comp he))

private theorem binary_max' {T : Type} {enc : T ↪ List Bool} {a b : T → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => max (a x) (b x)) enc encNat := by
  have h := (ComputableInPolyTime.binary_lt' ha hb).ite hb ha
  refine h.of_enc_eq (fun x => ?_)
  by_cases hx : a x < b x
  · simp [hx, max_eq_right hx.le]
  · simp [hx, max_eq_left (le_of_not_gt hx)]

theorem request_polytime : ComputableInPolyTime request encUnary encNat := by
  unfold request
  apply binary_max'
  · exact ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 3200).prod
        (ComputableInPolyTime.binary_add' restrictionDegree_polytime (.const 1)))
  · apply binary_max'
    · exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const 6).prod restrictionDegree_polytime)) (.const 3)
    · apply ComputableInPolyTime.unary_to_binary.comp
      have := innerDim_polytime
      fun_prop

private theorem clog_two_size {n : ℕ} (hn : 0 < n) : Nat.clog 2 n = (n - 1).size := by
  have hmin := Nat.le_pow_clog (by decide : 1 < 2) n
  have hsize := Nat.lt_size_self (n - 1)
  refine le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.mpr (by omega))

theorem fieldBits_polytime : ComputableInPolyTime fieldBits encUnary encUnary := by
  have h := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.binary_sub' request_polytime (.const 1))
  refine h.of_enc_eq (fun n => ?_)
  have hp : 0 < request n := lt_of_lt_of_le (by omega : 0 < 3200 * (restrictionDegree n + 1))
    (le_max_left _ _)
  simp only [fieldBits, Function.comp_apply, clog_two_size hp]

theorem fieldSize_polytime : ComputableInPolyTime fieldSize encUnary encNat :=
  ComputableInPolyTime.binary_two_pow.comp fieldBits_polytime

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLayout
