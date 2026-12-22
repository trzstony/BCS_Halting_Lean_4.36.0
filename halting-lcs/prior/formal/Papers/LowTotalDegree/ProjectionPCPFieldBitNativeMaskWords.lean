module

public import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeAmbient
public import Papers.LowTotalDegree.ProjectionPCPChosenParameters
import Mathlib.Tactic

/-! Polynomial-time enumeration of literal nonzero short-answer
coordinate masks, using the actual question-specific width. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskWords

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPFieldBitNativeAmbient

def maskBudget (n : ℕ) : ℕ := ambientBudget n ^ 6

theorem maskBudget_polytime : ComputableInPolyTime maskBudget encUnary encUnary :=
  (ComputableInPolyTime.unary_pow 6).comp ambientBudget_polytime

set_option exponentiation.threshold 2048 in
-- The existing ambient bound controls every question-specific mask width.
theorem maskBudget_bound {n w : ℕ} (hn : 2 < n)
    (hw : w ≤ (4 * innerDim n + 1) * fieldBits n + 1) :
    2 ^ w ≤ nativeLayoutFieldBudget (maskBudget n) := by
  have h₀ : n ^ 1600 ≤ ambientBudget n := Nat.pow_le_pow_left (by omega) _
  have hQ : fieldSize n ^ innerDim n ≤ ambientBudget n :=
    (chosen_inner_count n hn).trans h₀
  have hS : 1 ≤ innerDim n := (by decide : 1 ≤ 2).trans (inner_two n hn)
  have hql : 1 ≤ fieldSize n := Nat.one_le_pow _ _ (by decide)
  have hq : fieldSize n ≤ ambientBudget n := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hql hS).trans hQ
  have h2 : 2 ≤ ambientBudget n := by
    have he : 2 ^ 1 ≤ (n + 3) ^ 1600 :=
      (Nat.pow_le_pow_left (by omega) 1).trans (Nat.pow_le_pow_right (by omega) (by decide))
    simpa only [pow_one, ambientBudget] using he
  have he : (4 * innerDim n + 1) * fieldBits n + 1 =
      fieldBits n * innerDim n * 4 + fieldBits n + 1 := by ring
  calc
    2 ^ w ≤ 2 ^ ((4 * innerDim n + 1) * fieldBits n + 1) :=
      Nat.pow_le_pow_right (by decide) hw
    _ = (fieldSize n ^ innerDim n) ^ 4 * fieldSize n * 2 := by
      rw [he, pow_succ, pow_add, pow_mul, pow_mul]
      rfl
    _ ≤ ambientBudget n ^ 4 * ambientBudget n * ambientBudget n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hQ _) hq) h2
    _ = maskBudget n := by rw [maskBudget, ← pow_succ, ← pow_succ]
    _ ≤ _ := by unfold nativeLayoutFieldBudget; omega

def liveMask (w : List Bool) : Bool := !(w == List.replicate w.length false)

theorem liveMask_polytime : ComputableInPolyTime liveMask encBits encBool := by
  unfold liveMask
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.id'.beq
      ((ComputableInPolyTime.bitsReplicate false).comp ComputableInPolyTime.length_bits))

def maskWords (p : ℕ × ℕ) : List (List Bool) :=
  (nativeBoundedEnumeration (maskBudget p.1, p.2)).filter liveMask

theorem maskWords_polytime :
    ComputableInPolyTime maskWords (encPair encUnary encUnary) (encList encBits) := by
  apply ComputableInPolyTime.filterWithInput
    (nativeBoundedEnumeration_polytime.comp
      ((maskBudget_polytime.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  exact liveMask_polytime.comp (ComputableInPolyTime.snd _ _)

theorem maskWords_mem (p : ℕ × ℕ) (he : 2 ^ p.2 ≤ nativeLayoutFieldBudget (maskBudget p.1))
    (w : List Bool) : w ∈ maskWords p ↔ w.length = p.2 ∧ w ≠ List.replicate p.2 false := by
  unfold maskWords nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact he]
  simp only [List.mem_filter, Cslib.BitString.mem_enumList, liveMask, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h, by simpa only [h] using hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, by simpa only [h] using hn⟩

theorem maskWords_nodup (p : ℕ × ℕ) : (maskWords p).Nodup := by
  unfold maskWords nativeBoundedEnumeration
  rw [Cslib.BitString.enumList_eq_ofFn]
  apply List.Nodup.filter
  exact List.nodup_ofFn.mpr (List.ofFn_injective.comp (Cslib.BitString.equivFin _).symm.injective)

end Papers.LowTotalDegree.ProjectionPCPFieldBitNativeMaskWords
