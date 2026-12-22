module

public import Papers.LowTotalDegree.BCSHalting.FiniteMatrixSpecialization
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic

/-! Counted block decompositions for the Section 6 matrix groups.
For H the factors are the v entries, one middle diagonal, the B entries,
and the central c entries, in that order. This produces the exact named
block matrix without a hidden correction to its central column. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockDecomposition

open Matrix FiniteMatrixSpecialization
open scoped BigOperators

variable {I J K A : Type} [Ring A]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Pure upper-right block in a two-block split. -/
def upperRight (B : Matrix I J A) : (Matrix (I ⊕ J) (I ⊕ J) A)ˣ where
  val := fromBlocks 1 B 0 1
  inv := fromBlocks 1 (-B) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

theorem upperRight_zero : upperRight (0 : Matrix I J A) = 1 := by
  apply Units.ext
  exact fromBlocks_one

theorem upperRight_add (B C : Matrix I J A) :
    upperRight (B + C) = upperRight B * upperRight C := by
  apply Units.ext
  change _ = fromBlocks 1 B 0 1 * fromBlocks 1 C 0 1
  rw [fromBlocks_multiply]
  simp [upperRight, add_comm]

def leftDiag (J : Type) [Fintype J] [DecidableEq J] :
    (Matrix I I A)ˣ →* (Matrix (I ⊕ J) (I ⊕ J) A)ˣ where
  toFun B :=
    { val := fromBlocks B.val 0 0 1
      inv := fromBlocks B.inv 0 0 1
      val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
      inv_val := by simp [fromBlocks_multiply, fromBlocks_one] }
  map_one' := Units.ext fromBlocks_one
  map_mul' B C := by
    apply Units.ext
    change fromBlocks (B.val * C.val) 0 0 1 =
      fromBlocks B.val 0 0 1 * fromBlocks C.val 0 0 1
    simp [fromBlocks_multiply]

def rightDiag (I : Type) [Fintype I] [DecidableEq I] :
    (Matrix J J A)ˣ →* (Matrix (I ⊕ J) (I ⊕ J) A)ˣ where
  toFun B :=
    { val := fromBlocks 1 0 0 B.val
      inv := fromBlocks 1 0 0 B.inv
      val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
      inv_val := by simp [fromBlocks_multiply, fromBlocks_one] }
  map_one' := Units.ext fromBlocks_one
  map_mul' B C := by
    apply Units.ext
    change fromBlocks 1 0 0 (B.val * C.val) =
      fromBlocks 1 0 0 B.val * fromBlocks 1 0 0 C.val
    simp [fromBlocks_multiply]

/-- Placing one coefficient in the B block is the corresponding elementary entry. -/
theorem upperRight_single (i : I) (j : J) (a : A) :
    upperRight (Matrix.single i j a) =
      transvectionUnit (Sum.inl i) (Sum.inr j) (by simp) a := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [upperRight, transvectionUnit, Matrix.one_apply, Matrix.single]

/-- Concatenate two rectangular blocks over the column split. -/
def cols (B : Matrix I J A) (C : Matrix I K A) : Matrix I (J ⊕ K) A := fun i =>
  Sum.elim (B i) (C i)

def colsLeft : Matrix I J A →+ Matrix I (J ⊕ K) A where
  toFun B := cols B 0
  map_zero' := by ext i j; cases j <;> rfl
  map_add' B C := by ext i j; cases j <;> simp [cols]

def colsRight : Matrix I K A →+ Matrix I (J ⊕ K) A where
  toFun C := cols 0 C
  map_zero' := by ext i j; cases j <;> rfl
  map_add' B C := by ext i j; cases j <;> simp [cols]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem cols_sep (B : Matrix I J A) (C : Matrix I K A) :
    colsLeft B + colsRight C = cols B C := by
  ext i j
  cases j <;> simp [colsLeft, colsRight, cols]

/-- The two-block parabolic decomposition needs one diagonal block before
the unconstrained rectangular block. -/
def parabolic (D : (Matrix J J A)ˣ) (B : Matrix I J A) :
    (Matrix (I ⊕ J) (I ⊕ J) A)ˣ :=
  rightDiag I D * upperRight B

theorem parabolic_val (D : (Matrix J J A)ˣ) (B : Matrix I J A) :
    (parabolic D B).val = fromBlocks 1 B 0 D.val := by
  change fromBlocks 1 0 0 D.val * fromBlocks 1 B 0 1 = _
  simp [fromBlocks_multiply]

/-- One middle diagonal, one pure v block and the two top-right blocks,
multiplying to the actual H matrix. -/
def hBlock (L : (Matrix J J A)ˣ) (v : Matrix J K A)
    (B : Matrix I J A) (c : Matrix I K A) :
    (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ :=
  rightDiag I (upperRight v) * rightDiag I (leftDiag K L) *
    upperRight (colsLeft B) * upperRight (colsRight c)

theorem hBlock_val (L : (Matrix J J A)ˣ) (v : Matrix J K A)
    (B : Matrix I J A) (c : Matrix I K A) :
    (hBlock L v B c).val = fromBlocks 1 (cols B c) 0 (fromBlocks L.val v 0 (1 : Matrix K K A)) := by
  have hL : (upperRight v * leftDiag K L).val = fromBlocks L.val v 0 (1 : Matrix K K A) := by
    change fromBlocks 1 v 0 1 * fromBlocks L.val 0 0 1 = _
    simp [fromBlocks_multiply]
  have h : hBlock L v B c = parabolic (upperRight v * leftDiag K L) (cols B c) := by
    unfold hBlock parabolic
    rw [map_mul, ← cols_sep B c, upperRight_add, mul_assoc]
  rw [h, parabolic_val, hL]

section Counts

variable [Encodable I] [Encodable J] [Encodable K]

private theorem sorted_sum {U S : Type} [Fintype U] [Encodable U] [AddCommMonoid S]
    (f : U → S) : ((Encodable.sortedUniv U).map f).sum = ∑ u, f u := by
  change (Multiset.map f ((Encodable.sortedUniv U : List U) : Multiset U)).sum = _
  unfold Encodable.sortedUniv
  rw [Finset.sort_eq]
  rfl

omit [Encodable I] [Encodable J] in
private theorem upperRight_list_prod (bs : List (Matrix I J A)) :
    (bs.map upperRight).prod = upperRight bs.sum := by
  induction bs with
  | nil => simpa using (upperRight_zero (I := I) (J := J) (A := A)).symm
  | cons b bs ih => rw [List.map_cons, List.prod_cons, List.sum_cons, ih, upperRight_add]

/-- All individual coefficients of an arbitrary rectangle, in a fixed computable order. -/
def entries (B : Matrix I J A) : List (Matrix I J A) :=
  (Encodable.sortedUniv (I × J)).map fun ij => Matrix.single ij.1 ij.2 (B ij.1 ij.2)

theorem entries_length (B : Matrix I J A) :
    (entries B).length = Fintype.card I * Fintype.card J := by
  simp [entries, Encodable.sortedUniv, Fintype.card_prod]

theorem entries_sum (B : Matrix I J A) : (entries B).sum = B := by
  unfold entries
  rw [sorted_sum, Fintype.sum_prod_type]
  exact Matrix.sum_sum_single B

theorem rect_factors_prod (B : Matrix I J A) :
    ((entries B).map upperRight).prod = upperRight B := by
  rw [upperRight_list_prod, entries_sum]

/-- The parabolic B factors have exactly |I|·|J| entries. -/
theorem parabolic_factors (D : (Matrix J J A)ˣ) (B : Matrix I J A) :
    parabolic D B = rightDiag I D * ((entries B).map upperRight).prod :=
  congrArg (rightDiag I D * ·) (rect_factors_prod B).symm

def vFactors (v : Matrix J K A) : List (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ :=
  (entries v).map fun p => rightDiag I (upperRight p)

def bFactors (B : Matrix I J A) : List (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ :=
  (entries B).map fun p => upperRight (colsLeft p)

def cFactors (c : Matrix I K A) : List (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ :=
  (entries c).map fun p => upperRight (colsRight p)

omit [Encodable I] in
theorem vFactors_length (v : Matrix J K A) :
    (vFactors (I := I) v).length = Fintype.card J * Fintype.card K := by
  simp [vFactors, entries_length]

omit [Encodable K] in
theorem bFactors_length (B : Matrix I J A) :
    (bFactors (K := K) B).length = Fintype.card I * Fintype.card J := by
  simp [bFactors, entries_length]

omit [Encodable J] in
theorem cFactors_length (c : Matrix I K A) :
    (cFactors (J := J) c).length = Fintype.card I * Fintype.card K := by
  simp [cFactors, entries_length]

theorem hBlock_factors (L : (Matrix J J A)ˣ) (v : Matrix J K A)
    (B : Matrix I J A) (c : Matrix I K A) :
    hBlock L v B c =
      (vFactors v).prod * rightDiag I (leftDiag K L) * (bFactors B).prod * (cFactors c).prod := by
  have hv : (vFactors (I := I) v).prod = rightDiag I (upperRight v) := by
    change ((entries v).map ((⇑(rightDiag I)) ∘ upperRight)).prod = _
    rw [← List.map_map, ← map_list_prod, rect_factors_prod]
  have hb : (bFactors (K := K) B).prod = upperRight (colsLeft B) := by
    change ((entries B).map (upperRight ∘ (⇑colsLeft))).prod = _
    rw [← List.map_map, upperRight_list_prod, ← map_list_sum, entries_sum]
  have hc : (cFactors (J := J) c).prod = upperRight (colsRight c) := by
    change ((entries c).map (upperRight ∘ (⇑colsRight))).prod = _
    rw [← List.map_map, upperRight_list_prod, ← map_list_sum, entries_sum]
  rw [hv, hb, hc, hBlock]

end Counts

end Papers.LowTotalDegree.BCSHalting.MatrixBlockDecomposition
