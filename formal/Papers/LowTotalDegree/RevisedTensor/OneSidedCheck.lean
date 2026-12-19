module

public import Papers.LowTotalDegree.RevisedTensor.CheckedListPower
import Mathlib.Tactic

/-! The one-sided comparison used after (M6). -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N] [Fintype Q] [Fintype A] [Fintype I]

theorem rectSquare_sub_trace (U V : Matrix N N ℂ) :
    rectSquare (U - V) = rectSquare U + rectSquare V - 2 * (Uᴴ * V).trace.re := by
  have hs : (Vᴴ * U).trace.re = (Uᴴ * V).trace.re := by
    have he : Vᴴ * U = (Uᴴ * V)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [he, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [rectSquare, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, hs]
  ring

omit [Fintype Q] [Fintype I] in
theorem oneSidedCheck_point [DecidableEq N]
    (M K : A → Matrix N N ℂ) (hM : ∀ a, (M a).PosSemidef)
    (hK : ∀ a, (K a).IsHermitian) (hKsq : ∀ a, K a * K a = M a)
    (hKge : ∀ a, (K a - M a).PosSemidef) (hM1 : ∑ a, M a = 1)
    (W : Matrix N N ℂ) :
    (∑ a, rectSquare (K a * W * K a - K a * W)) ≤
      rectSquare W - ∑ a, (Wᴴ * M a * W * M a).trace.re := by
  have hl : (∑ a, rectSquare (K a * W)) = rectSquare W := by
    rw [left_gram_collapse]
    simp only [(hK _).eq, hKsq, hM1, Matrix.mul_one, rectSquare]
  have hcross (a : A) : (Wᴴ * M a * W * M a).trace.re ≤
      ((K a * W * K a)ᴴ * (K a * W)).trace.re := by
    have hc : ((K a * W * K a)ᴴ * (K a * W)).trace =
        (Wᴴ * M a * W * K a).trace := by
      simp only [Matrix.conjTranspose_mul, (hK a).eq]
      rw [Matrix.mul_assoc (K a) (Wᴴ * K a), Matrix.trace_mul_comm (K a)]
      simp only [← Matrix.mul_assoc, hKsq, Matrix.mul_assoc Wᴴ (K a) (K a)]
    rw [hc]
    have h := Comparison.re_trace_mul_nonneg
      ((hM a).conjTranspose_mul_mul_same W) (hKge a)
    simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using h
  have hd (a : A) : rectSquare (K a * W * K a) = (Wᴴ * M a * W * M a).trace.re :=
    block_sqrt_diagonal M K hK hKsq W a
  calc
    _ ≤ ∑ a, (rectSquare (K a * W) - (Wᴴ * M a * W * M a).trace.re) := by
      refine sum_le_sum fun a _ => ?_
      rw [rectSquare_sub_trace, hd]
      linarith only [hcross a]
    _ = _ := by rw [sum_sub_distrib, hl]

theorem oneSidedCheck_cost [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    (∑ x, p x * ∑ a, ∑ i, rectSquare (K x a * W i * K x a - K x a * W i)) ≤
      ∑ i, blockDefect p M (W i) := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hs (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hge (x : Q) (a : A) : (K x a - M x a).PosSemidef := by
    refine sqrt_effect_dominates ((hM x).1 a) ?_
    have he := sum_erase_add univ (M x) (mem_univ a)
    rw [(hM x).2] at he
    rw [← he, add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => (hM x).1 b
  change (∑ x, p x * ∑ a, ∑ i, rectSquare (K x a * W i * K x a - K x a * W i)) ≤ _
  have hswap (x : Q) : (∑ a, ∑ i, rectSquare (K x a * W i * K x a - K x a * W i)) =
      ∑ i, ∑ a, rectSquare (K x a * W i * K x a - K x a * W i) := Finset.sum_comm
  simp only [hswap]
  calc
    _ ≤ ∑ x, p x * ∑ i, (rectSquare (W i) -
          ∑ a, ((W i)ᴴ * M x a * W i * M x a).trace.re) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ =>
          oneSidedCheck_point (M x) (K x) (hM x).1 (hK x) (hs x) (hge x) (hM x).2 (W i)) (hp x)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [blockDefect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
      rfl


/-- Last comparison of M6, between the checked matrices and the one-sided list. -/
theorem stateCheck_oneSided [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 100000 : ℝ) ^ 8) :
    let K (x : Q) (a : A) := CFC.sqrt (M x a)
    let L (x : Q) := stateCheckFactor (K x) X
    √(∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * W i * (L x a)ᴴ - K x a * W i)) ≤
      √(∑ i, blockDefect p M (W i)) + 4 * (1 / 100000 : ℝ) ^ 2 := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let U (x : Q) (j : A × I) := L x j.1 * W j.2 * (L x j.1)ᴴ
  let V (x : Q) (j : A × I) := K x j.1 * W j.2 * K x j.1
  let Z (x : Q) (j : A × I) := K x j.1 * W j.2
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hKc (x : Q) (a : A) : (1 - (K x a)ᴴ * K x a).PosSemidef := by
    rw [(hK x a).eq, hsq, ← (hM x).2, ← sum_erase_add _ _ (mem_univ a), add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ fun b _ => (hM x).1 b
  have hLc (x : Q) (a : A) : (1 - (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_contraction (K x) (hK x) hX a
  have hc := weighted_double_sandwich_change p hp K L hKc hLc W hX.isHermitian hl hr
  have hsmall := stateCheck_small_change p hp hp1 M (fun x => (hM x).1)
    (fun x => (hM x).2) hX ht hδ
  have herror : √(∑ x, p x * ∑ j, rectSquare (U x j - V x j)) ≤
      4 * (1 / 100000 : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
    simpa only [Fintype.sum_prod_type, U, V, (hK _ _).eq] using
      hc.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have he₁ (x : Q) (j : A × I) : (V x j - Z x j) + (U x j - V x j) = U x j - Z x j := by abel
  have hh := rectSquare_weighted_triangle p hp (fun x j => V x j - Z x j)
    (fun x j => U x j - V x j)
  simp only [he₁] at hh
  have hv : √(∑ x, p x * ∑ j, rectSquare (V x j - Z x j)) ≤
      √(∑ i, blockDefect p M (W i)) := by
    simpa only [Fintype.sum_prod_type, V, Z] using
      Real.sqrt_le_sqrt (oneSidedCheck_cost p hp hp1 M hM W)
  simpa only [Fintype.sum_prod_type, U, Z] using hh.trans (add_le_add hv herror)

end Papers.LowTotalDegree.RevisedTensor
