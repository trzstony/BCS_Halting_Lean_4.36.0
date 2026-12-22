module

public import Papers.LowTotalDegree.BCSHalting.ElementaryPermutationRoots
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Every invertible binary matrix acts by an element of the actual
characteristic-two elementary group. This implements the manuscript's
inclusion Λ = SL_r(F₂) ≤ EL_r(A), using binary Gaussian elimination
already available in Mathlib. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryLinearElementary

open Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]

def scalarEmbedding : ZMod 2 →+* A := ZMod.castHom (dvd_refl 2) A

def binaryUnits : SpecialLinearGroup I (ZMod 2) →* (Matrix I I A)ˣ :=
  ((scalarEmbedding (A := A)).mapMatrix.toMonoidHom.comp
    (Matrix.SpecialLinearGroup.coeMonoidHom (ι := I) (R := ZMod 2))).toHomUnits

theorem binaryUnits_val (M : SpecialLinearGroup I (ZMod 2)) :
    (binaryUnits (A := A) M).val = (scalarEmbedding (A := A)).mapMatrix M.val := rfl

theorem binaryUnits_transvection (i j : I) (hij : i ≠ j) (b : ZMod 2) :
    binaryUnits (A := A) (Matrix.SpecialLinearGroup.transvection hij b) =
      transvectionUnit i j hij (scalarEmbedding b) := by
  apply Units.ext
  rw [binaryUnits_val, transvection_coe]
  change _ = 1 + Matrix.single i j (scalarEmbedding b)
  rw [map_add, map_one]
  congr 1
  exact Matrix.map_single i j b (scalarEmbedding (A := A))

theorem binary_eq_one_of_ne_zero : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide

theorem binaryUnits_mem_elementary (M : SpecialLinearGroup I (ZMod 2)) :
    binaryUnits (A := A) M ∈ elementary I A := by
  have hTrans (i j : I) (hij : i ≠ j) (b : ZMod 2) :
      binaryUnits (A := A) (Matrix.SpecialLinearGroup.transvection hij b) ∈ elementary I A := by
    rw [binaryUnits_transvection i j hij b]
    exact (root i j hij (scalarEmbedding (A := A) b)).property
  have hList (L : List (TransvectionStruct I (ZMod 2))) :
      binaryUnits (A := A) (L.map TransvectionStruct.toSpecialLinearGroup).prod ∈
        elementary I A := by
    induction L with
    | nil => rw [List.map_nil, List.prod_nil, map_one]; exact Subgroup.one_mem _
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, t.toSpecialLinearGroup_def]
      exact Subgroup.mul_mem _ (hTrans t.i t.j t.hij t.c) ih
  obtain ⟨L, L', d, hd, hM⟩ :=
    Matrix.SpecialLinearGroup.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd1 (i : I) : d i = 1 := binary_eq_one_of_ne_zero _ (diagonal_neZero d hd i)
  have hDiag : Matrix.SpecialLinearGroup.mk (Matrix.diagonal d) hd = 1 := by
    apply Subtype.ext
    simp [show d = fun _ => 1 from funext hd1]
  rw [hM, hDiag, mul_one, map_mul]
  exact Subgroup.mul_mem _ (hList L) (hList L')

def binarySL : SpecialLinearGroup I (ZMod 2) →* elementary I A where
  toFun M := ⟨binaryUnits M, binaryUnits_mem_elementary M⟩
  map_one' := Subtype.ext ((binaryUnits (A := A)).map_one)
  map_mul' U V := Subtype.ext ((binaryUnits (A := A)).map_mul U V)

theorem binarySL_injective [Nontrivial A] :
    Function.Injective (binarySL (I := I) (A := A)) := by
  intro U V h
  apply Subtype.ext
  ext i j
  have hh := congrArg (fun B : elementary I A => B.val.val i j) h
  change scalarEmbedding (A := A) (U.val i j) = scalarEmbedding (V.val i j) at hh
  exact (scalarEmbedding (A := A)).injective hh

/-- Over the two-element field every invertible matrix already has
determinant one. -/
def unitToSL (M : (Matrix I I (ZMod 2))ˣ) : SpecialLinearGroup I (ZMod 2) :=
  ⟨M.val, binary_eq_one_of_ne_zero _ (by
    exact Units.ne_zero (Units.map (Matrix.detMonoidHom : Matrix I I (ZMod 2) →* ZMod 2) M))⟩

def binaryGL : (Matrix I I (ZMod 2))ˣ →* elementary I A where
  toFun M := binarySL (unitToSL M)
  map_one' := by rw [show unitToSL (1 : (Matrix I I (ZMod 2))ˣ) = 1 from Subtype.ext rfl, map_one]
  map_mul' U V := by
    rw [show unitToSL (U * V) = unitToSL U * unitToSL V from Subtype.ext rfl, map_mul]

end Papers.LowTotalDegree.BCSHalting.BinaryLinearElementary
