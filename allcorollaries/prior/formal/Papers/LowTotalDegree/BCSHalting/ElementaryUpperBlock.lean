module

public import Papers.LowTotalDegree.BCSHalting.ElementaryDiagonalBlock
import Mathlib.Tactic

/-! The full additive rectangular upper block consists of actual
products of upper elementary roots. No uniform dimension bound or
commutativity of the coefficient ring is required. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryUpperBlock

open Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization ElementaryBlockColumns
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]
variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

abbrev Rect := Matrix D (Dᶜ : Set I) A

def matrixHom : Multiplicative (Rect (A := A) D) →* Matrix I I A where
  toFun M := Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D) (Matrix.fromBlocks 1 M.toAdd 0 1)
  map_one' := by
    change Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D) (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' X Y := by
    change Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
      (Matrix.fromBlocks 1 (X.toAdd + Y.toAdd) 0 1) =
      Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D) (Matrix.fromBlocks 1 X.toAdd 0 1) *
        Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D) (Matrix.fromBlocks 1 Y.toAdd 0 1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, add_comm]

def unitsHom : Multiplicative (Rect (A := A) D) →* (Matrix I I A)ˣ := (matrixHom D).toHomUnits

theorem unitsHom_single (i : D) (j : (Dᶜ : Set I)) (a : A) :
    unitsHom D (Multiplicative.ofAdd (Matrix.single i j a)) =
      transvectionUnit i.val j.val (fun h => j.property (h ▸ i.property)) a := by
  apply Units.ext
  change Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
    (Matrix.fromBlocks 1 (Matrix.single i j a) 0 1) = 1 + Matrix.single i.val j.val a
  have hBlocks : Matrix.fromBlocks (1 : Matrix D D A) (Matrix.single i j a) 0
      (1 : Matrix (Dᶜ : Set I) (Dᶜ : Set I) A) =
      1 + Matrix.single (Sum.inl i) (Sum.inr j) a := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.single]
  rw [hBlocks, map_add, map_one]
  congr 1
  ext x y
  change Matrix.single (Sum.inl i) (Sum.inr j) a
      ((Equiv.Set.sumCompl D).symm x) ((Equiv.Set.sumCompl D).symm y) =
    Matrix.single i.val j.val a x y
  simp only [Matrix.single, Matrix.of_apply, Equiv.eq_symm_apply,
    Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

theorem unitsHom_mem_upper_image (B : Rect (A := A) D) :
    unitsHom D (Multiplicative.ofAdd B) ∈
      (ElementaryBlockColumns.upper D).map (elementary I A).subtype := by
  let W := (ElementaryBlockColumns.upper (A := A) D).map (elementary I A).subtype
  let S : AddSubgroup (Rect (A := A) D) :=
    { carrier := {B | unitsHom D (Multiplicative.ofAdd B) ∈ W}
      zero_mem' := by change unitsHom D 1 ∈ W; rw [map_one]; exact W.one_mem
      add_mem' {X Y} hX hY := by
        change unitsHom D (Multiplicative.ofAdd X * Multiplicative.ofAdd Y) ∈ W
        rw [map_mul]
        exact W.mul_mem hX hY
      neg_mem' {X} hX := by
        change unitsHom D ((Multiplicative.ofAdd X)⁻¹) ∈ W
        rw [map_inv]
        exact W.inv_mem hX }
  change B ∈ S
  rw [Matrix.matrix_eq_sum_single B]
  apply AddSubgroup.sum_mem
  intro i _
  apply AddSubgroup.sum_mem
  intro j _
  change unitsHom D (Multiplicative.ofAdd (Matrix.single i j (B i j))) ∈ W
  rw [unitsHom_single]
  have hne : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
  exact ⟨root i.val j.val hne (B i j), upper_root_mem hne i.property j.property _, rfl⟩

end Papers.LowTotalDegree.BCSHalting.ElementaryUpperBlock
