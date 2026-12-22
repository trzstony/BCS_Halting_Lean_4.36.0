module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRectangularAction
import Mathlib.Tactic

/-! Concrete column and row lifts over a rectangular additive
matrix block. Unit shears add one whole slot to the anchor dual
slot, not one matrix cell at a time. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovFullSlotShears

open scoped BigOperators
open Matrix CorrectedCodeMatrixAction EJKassabovRectangularAction

variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Ring A]

def wholeColumn (j : J) (v : I → A) : Matrix I J A :=
  Matrix.of fun i k => if j = k then v i else 0

def wholeRow (i : I) (v : J → A) : Matrix I J A :=
  Matrix.of fun k j => if i = k then v j else 0

omit [Fintype I] [DecidableEq I] in
theorem wholeColumn_mul_single (k i j : J) (v : I → A) :
    wholeColumn k v * Matrix.single i j (1 : A) =
      if k = i then wholeColumn j v else 0 := by
  ext r c
  by_cases hc : c = j
  · subst c
    rw [Matrix.mul_single_apply_same, mul_one]
    by_cases hi : k = i <;> simp [wholeColumn, hi]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc]
    by_cases hi : k = i <;> simp [wholeColumn, hi, Ne.symm hc]

omit [Fintype J] [DecidableEq J] in
theorem single_mul_wholeRow (k i j : I) (v : J → A) :
    Matrix.single i j (1 : A) * wholeRow k v =
      if k = j then wholeRow i v else 0 := by
  ext r c
  by_cases hr : r = i
  · subst r
    rw [Matrix.single_mul_apply_same, one_mul]
    by_cases hj : k = j <;> simp [wholeRow, hj]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr]
    by_cases hj : k = j <;> simp [wholeRow, hj, Ne.symm hr]

omit [Fintype J] in
theorem wholeColumn_add_entries (j : J) (v : I → A) :
    wholeColumn j v = ∑ i, Matrix.single i j (v i) := by
  ext a b
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : j = b <;> simp [wholeColumn, Matrix.single, h]
  · intro i _ hi
    simp [Matrix.single, hi]
  · exact fun h => (h (Finset.mem_univ a)).elim

omit [Fintype I] in
theorem wholeRow_add_entries (i : I) (v : J → A) :
    wholeRow i v = ∑ j, Matrix.single i j (v j) := by
  ext a b
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single b]
  · by_cases h : i = a <;> simp [wholeRow, Matrix.single, h]
  · intro j _ hj
    simp [Matrix.single, hj]
  · exact fun h => (h (Finset.mem_univ b)).elim

def rowRoot (i j : I) (hij : i ≠ j) : elementary (I ⊕ J) A :=
  root (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) 1

def colRoot (i j : J) (hij : i ≠ j) : elementary (I ⊕ J) A :=
  root (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) 1

theorem row_shear_wholeRow (i j k : I) (hij : i ≠ j) (v : J → A) :
    rowRoot (J := J) i j hij * upper (wholeRow k v) * (rowRoot i j hij)⁻¹ =
      upper (wholeRow k v) * upper (if k = j then wholeRow i v else 0) := by
  unfold rowRoot
  rw [row_shear _ _ hij, Matrix.add_mul, Matrix.one_mul, single_mul_wholeRow, upper_add]

theorem col_shear_wholeCol [CharP A 2] (i j k : J) (hij : i ≠ j) (v : I → A) :
    colRoot (I := I) i j hij * upper (wholeColumn k v) * (colRoot i j hij)⁻¹ =
      upper (wholeColumn k v) * upper (if k = i then wholeColumn j v else 0) := by
  unfold colRoot
  rw [column_shear _ _ hij, Matrix.mul_add, Matrix.mul_one, wholeColumn_mul_single, upper_add]

end Papers.LowTotalDegree.BCSHalting.EJKassabovFullSlotShears
