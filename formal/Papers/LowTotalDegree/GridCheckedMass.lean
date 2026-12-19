module

public import Papers.LowTotalDegree.GridOffDiagonalCheck
import Mathlib.Tactic

/-! Exact grid state-check mass recurrence, including both the full-list
Gram loss and the unequal-outcome mass. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {N A I Q : Type*} [Fintype N] [Fintype A] [Fintype I] [Fintype Q]

omit [Fintype N] [Fintype I] [Fintype Q] in
/-- Splitting the complete answer array into equal and unequal outcomes. -/
private theorem complete_split [DecidableEq A] (f : A → A → ℝ) :
    (∑ a, ∑ b, f a b) = (∑ a, f a a) + ∑ a, ∑ b, if a ≠ b then f a b else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  classical
  calc
    _ = ∑ b, ((if a = b then f a b else 0) + (if a ≠ b then f a b else 0)) := by
      refine sum_congr rfl fun b _ => ?_
      by_cases h : a = b <;> simp [h]
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

/-- Full-list M6 mass lower bound, at the actual scale s = 2⁻¹². -/
theorem grid_stateCheck_mass [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x a, (M x a).PosSemidef)
    (hM1 : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.PosDef)
    (ht : (X * X).trace.re = 1)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hδ : blockDefect p M X ≤ (1 / 4096 : ℝ) ^ 8) :
    let L (x : Q) := stateCheckFactor (fun a => CFC.sqrt (M x a)) X
    (∑ i, rectSquare (W i)) - 2 * (∑ i, blockDefect p M (W i)) -
      40 * (1 / 4096 : ℝ) ^ 4 ≤
      ∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * W i * (L x a)ᴴ) := by
  classical
  let s : ℝ := 1 / 4096
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let L (x : Q) := stateCheckFactor (K x) X
  let g (x : Q) := ((X * X) * (1 - ∑ a, (L x a)ᴴ * L x a)).trace.re
  let complete (x : Q) (i : I) (a b : A) := rectSquare (L x a * W i * (L x b)ᴴ)
  let off := ∑ x, p x * ∑ i, ∑ a, ∑ b, if a ≠ b then complete x i a b else 0
  let total := ∑ x, p x * ∑ i, ∑ a, ∑ b, complete x i a b
  let diag := ∑ x, p x * ∑ a, ∑ i, complete x i a a
  let d := ∑ i, blockDefect p M (W i)
  let m := ∑ i, rectSquare (W i)
  let loss := 2 * ∑ x, p x * g x
  have hK (x : Q) (a : A) : (K x a).IsHermitian :=
    (CFC.sqrt_nonneg (M x a)).posSemidef.isHermitian
  have hsq (x : Q) (a : A) : K x a * K x a = M x a :=
    CFC.sqrt_mul_sqrt_self _ (hM x a).nonneg
  have hKsum (x : Q) : ∑ a, K x a * K x a = 1 := by simp only [hsq, hM1]
  have hKg (x : Q) : ∑ a, (K x a)ᴴ * K x a = 1 := by
    simpa only [(hK x _).eq] using hKsum x
  have hLg (x : Q) : (1 - ∑ a, (L x a)ᴴ * L x a).PosSemidef :=
    stateCheckFactor_gram_cap (K x) (hK x) hX
  have hd : 0 ≤ d := sum_nonneg fun i _ => blockDefect_nonneg p hp1 hp M K hK hsq hM1 (W i)
  have hfull (x : Q) : m - 2 * g x ≤ ∑ i, ∑ a, ∑ b, complete x i a b := by
    have h := full_list_mass_loss (L x) W (X * X) (hLg x) hl hr
    change m - (∑ i, ∑ a, ∑ b, complete x i a b) ≤ 2 * g x at h
    linarith
  have hT : m - loss ≤ total := by
    have h : (∑ x, p x * (m - 2 * g x)) ≤ total :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfull x) (hp x)
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul _ _ m, hp1, one_mul] at h
    have he : (∑ x, p x * (2 * g x)) = loss := by
      unfold loss
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rwa [he] at h
  have hsplit : total = diag + off := by
    have he (x : Q) (i : I) := complete_split (complete x i)
    simp only [total, he, sum_add_distrib, mul_add, diag, off]
    congr 1
    exact sum_congr rfl fun x _ => congrArg (p x * ·) sum_comm
  have hsmall := grid_stateCheck_small_change p hp hp1 M hM hM1 hX ht hδ
  change √(∑ x, p x * ∑ a, rectSquare ((L x a - K x a) * X)) ≤ 2 * s ^ 2 at hsmall
  have hoff : √off ≤ √d + 4 * s ^ 2 := by
    have h := off_diagonal_check_change p hp K L hKg hLg W hX.isHermitian hl hr
    simp only [(hK _ _).eq, defect_masked_single p hp1 M K hK hsq hM1 W] at h
    change √off ≤ √d + 2 * √(∑ x, p x * ∑ a, rectSquare ((L x a - K x a) * X)) at h
    exact h.trans (by linarith only [hsmall])
  have hoff₀ : 0 ≤ off := by
    refine sum_nonneg fun x _ => mul_nonneg (hp x) (sum_nonneg fun i _ =>
      sum_nonneg fun a _ => sum_nonneg fun b _ => ?_)
    split
    · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    · exact le_rfl
  have hoff' : off ≤ (√d + 4 * s ^ 2) ^ 2 := by
    rw [← Real.sq_sqrt hoff₀]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hoff
  have hcomm := block_sqrt_commutator_budget p hp1 hp M hM hM1 hX.isHermitian
  have hc : (∑ x, p x * ∑ a, rectSquare (K x a * X - X * K x a)) ≤ 2 * s ^ 8 :=
    hcomm.trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
  have hg : (∑ x, p x * g x) ≤
      ∑ x, p x * (checkEnvelope (K x) (X * X) - X * X).trace.re := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
    exact (stateCheck_gram_trace_cost (K x) (hK x) hX).trans_eq
      (checkEnvelope_reversed_trace (K x) (hKsum x) (X * X))
  have henv := checkEnvelope_weighted_cost p hp hp1 K hK hKsum hX.isHermitian ht
  have hs : √(2 * s ^ 8) = √(2 : ℝ) * s ^ 4 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show s ^ 8 = (s ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hloss : loss ≤ 4 * √(2 : ℝ) * s ^ 4 := by
    have hroot := Real.sqrt_le_sqrt hc
    rw [hs] at hroot
    change 2 * (∑ x, p x * g x) ≤ _
    linarith only [hg, henv, hroot]
  have hfinish : diag ≥ m - loss - (√d + 4 * s ^ 2) ^ 2 := by
    linarith only [hT, hsplit, hoff']
  exact grid_stateCheck_mass_recurrence hd hloss hfinish

end Papers.LowTotalDegree.Grid
