module

public import Papers.LowTotalDegree.GridAxisBlocks
import Mathlib.Tactic

/-! Hilbert–Schmidt decomposition of disagreement masks. The same matrix
entry may agree at one slot and disagree at the other, even when the two
questions happen to be the same point (the slot labels are independent). -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {H Sym : Type*} [Fintype H]

private theorem rectSquare_entries (B : Matrix H H ℂ) :
    rectSquare B = ∑ j, ∑ i, Complex.normSq (B i j) := by
  simp only [rectSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The restriction of the dilation to the entries that agree at the first
slot and disagree at the second slot. -/
noncomputable def agreeDisagreeMask (L R : H → Sym) (B : Matrix H H ℂ) : Matrix H H ℂ :=
  of fun i j =>
    (((1 - mismatch (L i) (L j)) * mismatch (R i) (R j) : ℝ) : ℂ) * B i j

/-- The deviation norm detects both directed disagreements exactly once. -/
theorem variation_square_eq_both (L R : H → Sym) (B : Matrix H H ℂ) :
    rectSquare (disagreeMask L B - disagreeMask R B) =
      rectSquare (agreeDisagreeMask L R B) + rectSquare (agreeDisagreeMask R L B) := by
  simp only [rectSquare_entries, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  classical
  by_cases hl : L i = L j <;> by_cases hr : R i = R j <;>
    simp [disagreeMask, agreeDisagreeMask, mismatch, hl, hr]

theorem one_direction_variation_le (L R : H → Sym) (B : Matrix H H ℂ) :
    rectSquare (agreeDisagreeMask L R B) ≤ rectSquare (disagreeMask L B - disagreeMask R B) := by
  rw [variation_square_eq_both]
  exact le_add_of_nonneg_right
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Off-diagonal symbol blocks are orthogonal in Hilbert–Schmidt norm. Using
the original symbol labels as block indices does not inflate the norm. -/
theorem disagreeMask_square_eq_sum [Fintype Sym] [DecidableEq Sym]
    (L : H → Sym) (B : Matrix H H ℂ) :
    rectSquare (disagreeMask L B) =
      ∑ a, ∑ b, if a ≠ b then
        rectSquare (symbolProjector L a * B * symbolProjector L b) else 0 := by
  classical
  have h (e : Prop) [Decidable e] (f : H → H → ℝ) : (if e then ∑ j, ∑ i, f i j else 0 : ℝ) =
      ∑ j : H, ∑ i : H, if e then f i j else 0 := by
    by_cases he : e <;> simp [he]
  simp only [rectSquare_entries, h]
  have hswap (f : Sym → Sym → H → H → ℝ) :
      (∑ a, ∑ b, ∑ j, ∑ i, f a b j i) = ∑ j, ∑ i, ∑ a, ∑ b, f a b j i := by
    calc
      _ = ∑ a, ∑ j, ∑ b, ∑ i, f a b j i := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ i, f a b j i := sum_comm
      _ = ∑ j, ∑ a, ∑ i, ∑ b, f a b j i :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he (a b : Sym) : (symbolProjector L a * B * symbolProjector L b) i j =
      if L i = a ∧ L j = b then B i j else 0 := by
    simp only [symbolProjector, mul_diagonal, diagonal_mul]
    by_cases ha : L i = a <;> by_cases hb : L j = b <;> simp [ha, hb]
  simp only [he]
  rw [Finset.sum_eq_single (L i)]
  · rw [Finset.sum_eq_single (L j)]
    · by_cases hh : L i = L j <;> simp [disagreeMask, mismatch, hh]
    · intro b _ hb
      by_cases hx : L i ≠ b <;> simp [hx, Ne.symm hb]
    · simp
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    by_cases hx : a ≠ b <;> simp [hx, Ne.symm ha]
  · simp

end Papers.LowTotalDegree.Grid
