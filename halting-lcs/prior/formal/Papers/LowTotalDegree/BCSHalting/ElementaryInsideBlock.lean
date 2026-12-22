module

public import Papers.LowTotalDegree.BCSHalting.ElementaryDiagonalBlock
public import Papers.LowTotalDegree.BCSHalting.ElementaryInsideNormalizer
import Mathlib.Tactic

/-! A genuine elementary matrix on the distinguished index type is
included into the top-left diagonal block, which normalizes the
coordinate-span stabilizer. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryInsideBlock

open Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization ElementaryBlockColumns

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]
variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

def matrixInclusion : Matrix D D A →* Matrix I I A where
  toFun M := Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
    (Matrix.fromBlocks M 0 0 (1 : Matrix (Dᶜ : Set I) (Dᶜ : Set I) A))
  map_one' := by rw [Matrix.fromBlocks_one, map_one]
  map_mul' X Y := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

def unitInclusion : (Matrix D D A)ˣ →* (Matrix I I A)ˣ := Units.map (matrixInclusion D)

theorem unitInclusion_root (i j : D) (hij : i ≠ j) (a : A) :
    unitInclusion D (transvectionUnit i j hij a) =
      transvectionUnit i.val j.val (fun h => hij (Subtype.ext h)) a := by
  apply Units.ext
  change Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
    (Matrix.fromBlocks (1 + Matrix.single i j a) 0 0 (1 : Matrix (Dᶜ : Set I) (Dᶜ : Set I) A)) =
      1 + Matrix.single i.val j.val a
  have hBlocks : Matrix.fromBlocks (1 + Matrix.single i j a) 0 0
      (1 : Matrix (Dᶜ : Set I) (Dᶜ : Set I) A) = 1 + Matrix.single (Sum.inl i) (Sum.inl j) a := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.single]
  rw [hBlocks, map_add, map_one]
  congr 1
  ext x y
  change Matrix.single (Sum.inl i) (Sum.inl j) a
    ((Equiv.Set.sumCompl D).symm x) ((Equiv.Set.sumCompl D).symm y) =
      Matrix.single i.val j.val a x y
  simp only [Matrix.single, Matrix.of_apply, Equiv.eq_symm_apply, Equiv.Set.sumCompl_apply_inl]

theorem unitInclusion_mem_inside_image {M : (Matrix D D A)ˣ} (hM : M ∈ elementary D A) :
    unitInclusion D M ∈ (ElementaryBlockColumns.diagonal Dᶜ).map (elementary I A).subtype := by
  let W := (ElementaryBlockColumns.diagonal (A := A) Dᶜ).map (elementary I A).subtype
  have hLe : elementary D A ≤ W.comap (unitInclusion D) := by
    unfold elementary
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, a, rfl⟩
    change unitInclusion D (transvectionUnit i j hij a) ∈ W
    rw [unitInclusion_root]
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    exact ⟨root i.val j.val hne a,
      Subgroup.subset_closure ⟨i.val, j.val, hne, fun h => h i.property,
        fun h => h j.property, a, rfl⟩, rfl⟩
  exact hLe hM

end Papers.LowTotalDegree.BCSHalting.ElementaryInsideBlock
