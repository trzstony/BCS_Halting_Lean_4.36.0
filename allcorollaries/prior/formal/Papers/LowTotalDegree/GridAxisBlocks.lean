module

public import Papers.LowTotalDegree.GridResampling
import Mathlib.Tactic

/-! Exact disagreement-mask comparison in a dilated axis measurement. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function Matrix
open scoped BigOperators

variable {A Sym : Type*} [Fintype A] [Nonempty A]

/-- Squaring the difference of two disagreement indicators counts disagreement
in precisely one of the two independent positions. -/
theorem axis_block_variation (f g : A → Sym) :
    (𝔼 a, 𝔼 b, (mismatch (f a) (g a) - mismatch (f b) (g b)) ^ 2) =
      2 * (1 - distance f g) * distance f g := by
  classical
  let h := fun a => mismatch (f a) (g a)
  have hs (a : A) : h a ^ 2 = h a := by
    by_cases hh : f a = g a <;> simp [h, mismatch, hh]
  have ht (a b : A) : (h a - h b) ^ 2 = h a + h b - 2 * h a * h b := by
    rw [show (h a - h b) ^ 2 = h a ^ 2 + h b ^ 2 - 2 * h a * h b by ring, hs, hs]
  change (𝔼 a, 𝔼 b, (h a - h b) ^ 2) = _
  simp only [ht, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    ← expect_mul]
  change distance f g + distance f g - 2 * distance f g * distance f g = _
  ring

/-- The exact per-block multiplicative bound. Identical words require no distance
hypothesis, since their disagreement mask vanishes identically. -/
theorem axis_block_variation_le {C : Set (A → Sym)} {α : ℝ}
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    {f g : A → Sym} (hf : f ∈ C) (hg : g ∈ C) :
    (𝔼 a, 𝔼 b, (mismatch (f a) (g a) - mismatch (f b) (g b)) ^ 2) ≤
      2 * α * distance f g := by
  classical
  rw [axis_block_variation]
  by_cases h : f = g
  · subst g; simp [distance]
  · exact mul_le_mul_of_nonneg_right (by linarith [hC f hf g hg h])
      (expect_nonneg fun a _ => mismatch_nonneg (f a) (g a))

variable {H : Type*} [Fintype H]

/-- Retain just those matrix entries connecting two labels giving different
answers at the specified slot. -/
noncomputable def disagreeMask (label : H → Sym) (B : Matrix H H ℂ) : Matrix H H ℂ :=
  Matrix.of fun i j => (mismatch (label i) (label j) : ℂ) * B i j

private theorem rectSquare_entries (B : Matrix H H ℂ) :
    RevisedTensor.rectSquare B = ∑ j, ∑ i, Complex.normSq (B i j) := by
  simp only [RevisedTensor.rectSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The sum of squared Hilbert–Schmidt norms of the entrywise differences
obeys the same exact factor as the scalar indicator. -/
theorem axis_hs_block_variation {C : Set (A → Sym)} {α : ℝ}
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (word : H → A → Sym) (hword : ∀ i, word i ∈ C) (B : Matrix H H ℂ) :
    (𝔼 a, 𝔼 b, RevisedTensor.rectSquare
      (disagreeMask (fun i => word i a) B - disagreeMask (fun i => word i b) B)) ≤
      2 * α * (𝔼 a, RevisedTensor.rectSquare (disagreeMask (fun i => word i a) B)) := by
  have ht (a b : A) (i j : H) :
      Complex.normSq ((disagreeMask (fun i => word i a) B -
        disagreeMask (fun i => word i b) B) i j) =
        (mismatch (word i a) (word j a) - mismatch (word i b) (word j b)) ^ 2 *
          Complex.normSq (B i j) := by
    simp only [disagreeMask, Matrix.sub_apply, Matrix.of_apply, ← sub_mul,
      ← Complex.ofReal_sub, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  have hs (a : A) (i j : H) :
      Complex.normSq (disagreeMask (fun i => word i a) B i j) =
        mismatch (word i a) (word j a) * Complex.normSq (B i j) := by
    have h : mismatch (word i a) (word j a) * mismatch (word i a) (word j a) =
        mismatch (word i a) (word j a) := by
      classical
      by_cases hh : word i a = word j a <;> simp [mismatch, hh]
    simp only [disagreeMask, Matrix.of_apply, Complex.normSq_mul, Complex.normSq_ofReal, h]
  simp only [rectSquare_entries, ht, hs, expect_sum_comm, ← expect_mul, Finset.mul_sum]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (axis_block_variation_le hC (hword i) (hword j))
    (Complex.normSq_nonneg _)


omit [Fintype H] in
/-- Diagonal projection onto the dilation blocks with a given symbol. -/
noncomputable def symbolProjector (label : H → Sym) (a : Sym) : Matrix H H ℂ := by
  classical
  exact diagonal fun i => if label i = a then 1 else 0

/-- The entrywise mask is exactly the operator D_x in the manuscript. -/
theorem disagreeMask_eq_remove_diagonal [Fintype Sym] (label : H → Sym) (B : Matrix H H ℂ) :
    disagreeMask label B = B - ∑ a, symbolProjector label a * B * symbolProjector label a := by
  classical
  ext i j
  simp only [disagreeMask, Matrix.of_apply, Matrix.sub_apply, Matrix.sum_apply,
    symbolProjector, mul_diagonal, diagonal_mul]
  rw [Finset.sum_eq_single (label j)]
  · by_cases h : label i = label j <;> simp [mismatch, h]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

variable {K : Type*} [Fintype K] {m : ℕ}

/-- Axis questions are indexed by their direction and key, so both positions use
exactly the same operator before the disagreement masks are applied. For each
axis the legal word assigned to a dilation coordinate may differ. -/
theorem sampled_axis_hs_variation {C : Set (A → Sym)} {α : ℝ}
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (base : A) (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (word : Fin m → Point m A → H → A → Sym) (hword : ∀ i q j, word i q j ∈ C)
    (B : Fin m → Point m A → K → Matrix H H ℂ) :
    axisPairAvg (fun i x z =>
      ∑ k, p k * RevisedTensor.rectSquare
        (disagreeMask (fun j => word i (axisKey base i x) j (x i)) (B i (axisKey base i x) k) -
         disagreeMask (fun j => word i (axisKey base i x) j (z i)) (B i (axisKey base i x) k))) ≤
      2 * α * (𝔼 i : Fin m, 𝔼 x : Point m A, ∑ k, p k * RevisedTensor.rectSquare
        (disagreeMask (fun j => word i (axisKey base i x) j (x i))
          (B i (axisKey base i x) k))) := by
  unfold axisPairAvg
  simp only [update_self, mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [expect_axis_positions base i (fun q a b =>
    ∑ k, p k * RevisedTensor.rectSquare
      (disagreeMask (fun j => word i q j a) (B i q k) -
       disagreeMask (fun j => word i q j b) (B i q k))),
    expect_axis_position base i (fun q a => 2 * α *
      ∑ k, p k * RevisedTensor.rectSquare (disagreeMask (fun j => word i q j a) (B i q k)))]
  refine expect_le_expect fun x _ => ?_
  simp only [← mul_expect, expect_sum_comm, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (axis_hs_block_variation hC (word i (axisKey base i x)) (hword i _) (B i (axisKey base i x) k))
    (hp k)

end Papers.LowTotalDegree.Grid
