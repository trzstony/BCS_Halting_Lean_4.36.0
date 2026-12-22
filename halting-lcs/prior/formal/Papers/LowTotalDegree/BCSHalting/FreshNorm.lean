module

public import Papers.LowTotalDegree.BCSHalting.FreshFeasibility
public import Papers.LowTotalDegree.RevisedTensor.DilationReplacement
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder

variable {N H J I A T : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype I] [Fintype A] [Fintype T]

omit [Fintype A] [Fintype T] in
theorem rectangular_state_gram_bound
    (Z : Matrix H N ℂ) (U : I → Matrix N J ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hU : (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef) :
    (∑ i, rectSquare (Z * U i)) ≤ rectSquare (Z * X) := by
  have ht := (Complex.nonneg_iff.mp
    (hU.mul_mul_conjTranspose_same Z).trace_nonneg).1
  simp only [rectSquare_trace_output, Matrix.conjTranspose_mul, hX.eq, Matrix.mul_assoc,
    ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at ht ⊢
  simpa only [Matrix.sum_mul, Matrix.mul_assoc] using sub_nonneg.mp ht

open scoped Classical in
theorem fresh_one_leg_state_replacement
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U : T → I → Matrix N J ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hU : ∀ t, (X * X - ∑ i, U t i * (U t i)ᴴ).PosSemidef)
    (P R : T → A → Matrix H N ℂ) (keep : T → I → A → Prop) :
    √(∑ t, p t * ∑ i, ∑ a, if keep t i a then rectSquare (P t a * U t i) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ a, if keep t i a then rectSquare (R t a * U t i) else 0) +
      √(∑ t, p t * ∑ a, rectSquare ((P t a - R t a) * X)) := by
  let F (P : T → A → Matrix H N ℂ) (t : T) (j : I × A) :=
    if keep t j.1 j.2 then P t j.2 * U t j.1 else 0
  let D (t : T) (a : A) := P t a - R t a
  have he (t) (j : I × A) : F R t j + F D t j = F P t j := by
    by_cases h : keep t j.1 j.2
    · simp only [F, D, h, ite_true, Matrix.sub_mul]
      abel
    · simp [F, h]
  have hnorm (P : T → A → Matrix H N ℂ) (t : T) (j : I × A) :
      rectSquare (F P t j) = if keep t j.1 j.2 then rectSquare (P t j.2 * U t j.1) else 0 := by
    by_cases h : keep t j.1 j.2 <;> simp [F, h, rectSquare]
  have htri := rectSquare_weighted_triangle p hp (F R) (F D)
  simp only [he, hnorm, Fintype.sum_prod_type] at htri
  refine htri.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  have hbound := rectangular_state_gram_bound (D t a) (U t) hX (hU t)
  refine (sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => ?_).trans hbound
  by_cases h : keep t i a
  · simp only [h, ite_true]
    exact le_rfl
  · simp only [h, ite_false]
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

open scoped Classical in
theorem fresh_one_leg_replacement [DecidableEq N]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U : I → Matrix N J ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    (P R : T → A → Matrix H N ℂ) (keep : T → I → A → Prop) :
    √(∑ t, p t * ∑ i, ∑ a, if keep t i a then rectSquare (P t a * U i) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ a, if keep t i a then rectSquare (R t a * U i) else 0) +
      √(∑ t, p t * ∑ a, rectSquare (P t a - R t a)) := by
  simpa only [Matrix.mul_one] using fresh_one_leg_state_replacement p hp (fun _ => U)
    (X := 1) Matrix.isHermitian_one (fun _ => by rwa [Matrix.one_mul]) P R keep

open scoped Classical in
theorem fresh_grouped_projection_replacement [DecidableEq N] [DecidableEq H]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (U : I → Matrix N J ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    (E : T → A → Matrix H H ℂ) (hE : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (P R : T → A → Matrix H N ℂ) (label : T → I → A) (keep : T → I → A → Prop) :
    √(∑ t, p t * ∑ i, ∑ a,
      if keep t i a then rectSquare (E t a * P t (label t i) * U i) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ a,
        if keep t i a then rectSquare (E t a * R t (label t i) * U i) else 0) +
      √(∑ t, p t * ∑ a, rectSquare (P t a - R t a)) := by
  let F (P : T → A → Matrix H N ℂ) (t : T) (j : I × A) :=
    if keep t j.1 j.2 then E t j.2 * P t (label t j.1) * U j.1 else 0
  let D (t : T) (a : A) := P t a - R t a
  have he (t) (j : I × A) : F R t j + F D t j = F P t j := by
    by_cases h : keep t j.1 j.2
    · simp only [F, D, h, ite_true, Matrix.mul_sub, Matrix.sub_mul]
      abel
    · simp [F, h]
  have hnorm (P : T → A → Matrix H N ℂ) (t : T) (j : I × A) :
      rectSquare (F P t j) =
        if keep t j.1 j.2 then rectSquare (E t j.2 * P t (label t j.1) * U j.1) else 0 := by
    by_cases h : keep t j.1 j.2 <;> simp [F, h, rectSquare]
  have htri := rectSquare_weighted_triangle p hp (F R) (F D)
  simp only [he, hnorm, Fintype.sum_prod_type] at htri
  refine htri.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
  calc
    _ ≤ ∑ i, ∑ a, rectSquare (E t a * D t (label t i) * U i) := by
      refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
      by_cases h : keep t i a
      · simp [h]
      · simp only [h, ite_false]
        exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    _ = ∑ i, rectSquare (D t (label t i) * U i) := by
      refine sum_congr rfl fun i _ => ?_
      simpa only [Matrix.mul_assoc, hE, Matrix.mul_one, rectSquare] using
        left_gram_collapse (D t (label t i) * U i) (E t)
    _ ≤ ∑ a, rectSquare (D t a) := by
      have hsum := sum_fiberwise_eq_sum_filter (s := (univ : Finset I))
        (t := (univ : Finset A)) (g := label t) (f := fun i => rectSquare (D t (label t i) * U i))
      simp only [mem_univ, filter_true] at hsum
      rw [← hsum]
      refine sum_le_sum fun a _ => ?_
      have hbound := rectangular_state_gram_bound (D t a) U
        (X := 1) Matrix.isHermitian_one (by rwa [Matrix.one_mul])
      rw [Matrix.mul_one] at hbound
      calc
        _ = ∑ i ∈ univ.filter (fun i => label t i = a), rectSquare (D t a * U i) :=
          sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ ≤ ∑ i, rectSquare (D t a * U i) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
            (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
        _ ≤ _ := hbound

end Papers.LowTotalDegree.BCSHalting
