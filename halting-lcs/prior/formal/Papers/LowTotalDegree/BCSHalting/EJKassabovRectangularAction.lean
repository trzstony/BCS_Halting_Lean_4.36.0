module

public import Papers.LowTotalDegree.BCSHalting.EJElementaryBlocks
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries
import Mathlib.Tactic

/-! Concrete rectangular additive subgroup and its two diagonal
shear actions for the Kassabov relative estimate (EJ Appendix A).
All operators are roots of the same elementary matrix group. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRectangularAction

open CorrectedCodeMatrixAction FiniteMatrixSpecialization MatrixBlockDecomposition
open MatrixBlockFactorEntries Matrix

variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Ring A]

def upperMapBase : Multiplicative (Matrix I J A) →* (Matrix (I ⊕ J) (I ⊕ J) A)ˣ where
  toFun B := upperRight B.toAdd
  map_one' := upperRight_zero
  map_mul' B C := upperRight_add B.toAdd C.toAdd

theorem upperMapBase_mem (B : Matrix I J A) :
    upperMapBase (Multiplicative.ofAdd B) ∈ elementary (I ⊕ J) A := by
  let f : Multiplicative (Matrix I J A) →* (Matrix (I ⊕ J) (I ⊕ J) A)ˣ := upperMapBase
  let S : AddSubgroup (Matrix I J A) :=
    ((elementary (I ⊕ J) A).comap f).toAddSubgroup
  change B ∈ S
  rw [Matrix.matrix_eq_sum_single B]
  apply AddSubgroup.sum_mem
  intro i _
  apply AddSubgroup.sum_mem
  intro j _
  change upperRight (Matrix.single i j (B i j)) ∈ elementary (I ⊕ J) A
  rw [upperRight_single]
  exact (root (Sum.inl i) (Sum.inr j) (by simp) (B i j)).property

def upperMap : Multiplicative (Matrix I J A) →* elementary (I ⊕ J) A :=
  upperMapBase.codRestrict _ (fun B => upperMapBase_mem B.toAdd)

def upper (B : Matrix I J A) : elementary (I ⊕ J) A := upperMap (Multiplicative.ofAdd B)

theorem upper_add (B C : Matrix I J A) : upper (B + C) = upper B * upper C :=
  map_mul upperMap (Multiplicative.ofAdd B) (Multiplicative.ofAdd C)

theorem upper_zero : upper (0 : Matrix I J A) = 1 := map_one upperMap

theorem upper_single (i : I) (j : J) (a : A) :
    upper (Matrix.single i j a) = root (Sum.inl i) (Sum.inr j) (by simp) a :=
  Subtype.ext (upperRight_single i j a)

theorem upper_commute (B C : Matrix I J A) : Commute (upper B) (upper C) := by
  change upper B * upper C = upper C * upper B
  rw [← upper_add, ← upper_add, add_comm]

theorem upper_involutive [CharP A 2] (B : Matrix I J A) : upper B * upper B = 1 := by
  rw [← upper_add]
  have he : B + B = 0 := by ext i j; exact CharTwo.add_self_eq_zero (B i j)
  rw [he, upper_zero]

theorem leftDiag_upper_conj (L : (Matrix I I A)ˣ) (B : Matrix I J A) :
    leftDiag J L * upperRight B * (leftDiag J L)⁻¹ = upperRight (L.val * B) := by
  apply Units.ext
  change fromBlocks L.val 0 0 (1 : Matrix J J A) * fromBlocks 1 B 0 1 *
    fromBlocks L.inv 0 0 1 = fromBlocks 1 (L.val * B) 0 1
  simp [fromBlocks_multiply]

theorem rightDiag_upper_conj (L : (Matrix J J A)ˣ) (B : Matrix I J A) :
    rightDiag I L * upperRight B * (rightDiag I L)⁻¹ = upperRight (B * L.inv) := by
  apply Units.ext
  change fromBlocks (1 : Matrix I I A) 0 0 L.val * fromBlocks 1 B 0 1 *
    fromBlocks 1 0 0 L.inv = fromBlocks 1 (B * L.inv) 0 1
  simp [fromBlocks_multiply]

theorem row_shear (i j : I) (hij : i ≠ j) (a : A) (B : Matrix I J A) :
    root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij) a * upper B *
        (root (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a)⁻¹ =
      upper ((1 + Matrix.single i j a) * B) := by
  apply Subtype.ext
  change transvectionUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a * upperRight B *
    (transvectionUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a)⁻¹ = _
  rw [← leftDiag_transvection J hij]
  exact leftDiag_upper_conj (transvectionUnit i j hij a) B

theorem column_shear [CharP A 2] (i j : J) (hij : i ≠ j) (a : A) (B : Matrix I J A) :
    root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij) a * upper B *
        (root (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) a)⁻¹ =
      upper (B * (1 + Matrix.single i j a)) := by
  apply Subtype.ext
  change transvectionUnit (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) a * upperRight B *
    (transvectionUnit (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) a)⁻¹ = _
  rw [← rightDiag_transvection I hij]
  have h := rightDiag_upper_conj (transvectionUnit i j hij a) B
  change _ = upperRight (B * (1 + Matrix.single i j (-a))) at h
  rwa [CharTwo.neg_eq] at h

/-- A row shear changes only the corresponding rectangular row in
the additive coordinates, and multiplies the coefficient on the left. -/
theorem row_shear_single_at (i j : I) (hij : i ≠ j) (k : J) (a b : A) :
    root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij) a *
        upper (Matrix.single j k b) *
      (root (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a)⁻¹ =
        upper (Matrix.single j k b) * upper (Matrix.single i k (a * b)) := by
  rw [row_shear _ _ hij, Matrix.add_mul, Matrix.one_mul, Matrix.single_mul_single_same,
    upper_add]

theorem row_shear_single_away (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (l : J) (a b : A) :
    root (Sum.inl (β := J) i) (Sum.inl j) (Sum.inl_injective.ne hij) a *
        upper (Matrix.single k l b) *
      (root (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a)⁻¹ =
        upper (Matrix.single k l b) := by
  rw [row_shear _ _ hij, Matrix.add_mul, Matrix.one_mul,
    Matrix.single_mul_single_of_ne a i j k hjk b,
    add_zero]

/-- A column shear changes only the corresponding rectangular column
in characteristic two, multiplying the coefficient on the right. -/
theorem column_shear_single_at [CharP A 2] (i j : J) (hij : i ≠ j) (k : I) (a b : A) :
    root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij) a *
        upper (Matrix.single k i b) *
      (root (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) a)⁻¹ =
        upper (Matrix.single k i b) * upper (Matrix.single k j (b * a)) := by
  rw [column_shear _ _ hij, Matrix.mul_add, Matrix.mul_one, Matrix.single_mul_single_same,
    upper_add]

theorem column_shear_single_away [CharP A 2] (i j k : J) (hij : i ≠ j) (hki : k ≠ i)
    (l : I) (a b : A) :
    root (Sum.inr (α := I) i) (Sum.inr j) (Sum.inr_injective.ne hij) a *
        upper (Matrix.single l k b) *
      (root (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) a)⁻¹ =
        upper (Matrix.single l k b) := by
  rw [column_shear _ _ hij, Matrix.mul_add, Matrix.mul_one,
    Matrix.single_mul_single_of_ne b l k i hki a, add_zero]

end Papers.LowTotalDegree.BCSHalting.EJKassabovRectangularAction
