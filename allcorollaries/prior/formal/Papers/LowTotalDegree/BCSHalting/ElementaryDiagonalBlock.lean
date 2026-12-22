module

public import Papers.LowTotalDegree.BCSHalting.ElementaryBlockColumns
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

/-! The complementary elementary block is exactly the elementary group
on the complementary index type, embedded as a genuine diagonal
matrix block. This connects the movement input for §7 directly to
the cited Kazhdan constant for `EL_m(A)`. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryDiagonalBlock

open Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization ElementaryBlockColumns

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]
variable (D : Set I) [DecidablePred (· ∈ D)] [Fintype D] [Fintype (Dᶜ : Set I)]

def matrixInclusion : Matrix (Dᶜ : Set I) (Dᶜ : Set I) A →* Matrix I I A where
  toFun M := Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D) (Matrix.fromBlocks 1 0 0 M)
  map_one' := by rw [Matrix.fromBlocks_one, map_one]
  map_mul' X Y := by
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

theorem matrixInclusion_injective : Function.Injective (matrixInclusion (A := A) D) := by
  intro X Y h
  have he := (Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)).injective h
  ext i j
  exact congrArg (fun M : Matrix (D ⊕ (Dᶜ : Set I)) (D ⊕ (Dᶜ : Set I)) A =>
    M (Sum.inr i) (Sum.inr j)) he

def unitInclusion : (Matrix (Dᶜ : Set I) (Dᶜ : Set I) A)ˣ →* (Matrix I I A)ˣ :=
  Units.map (matrixInclusion D)

theorem unitInclusion_injective : Function.Injective (unitInclusion (A := A) D) := by
  intro X Y h
  apply Units.ext
  exact matrixInclusion_injective D (congrArg Units.val h)

theorem unitInclusion_root (i j : (Dᶜ : Set I)) (hij : i ≠ j) (a : A) :
    unitInclusion D (transvectionUnit i j hij a) =
      transvectionUnit i.val j.val (fun h => hij (Subtype.ext h)) a := by
  apply Units.ext
  change Matrix.reindexRingEquiv A (Equiv.Set.sumCompl D)
    (Matrix.fromBlocks 1 0 0 (1 + Matrix.single i j a)) = 1 + Matrix.single i.val j.val a
  have hBlocks : Matrix.fromBlocks (1 : Matrix D D A) 0 0 (1 + Matrix.single i j a) =
      1 + Matrix.single (Sum.inr i) (Sum.inr j) a := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.single]
  rw [hBlocks, map_add, map_one]
  congr 1
  ext x y
  change Matrix.single (Sum.inr i) (Sum.inr j) a
      ((Equiv.Set.sumCompl D).symm x) ((Equiv.Set.sumCompl D).symm y) =
    Matrix.single i.val j.val a x y
  simp only [Matrix.single, Matrix.of_apply, Equiv.eq_symm_apply, Equiv.Set.sumCompl_apply_inr]

/-- The exact image equality between the complementary elementary
subgroup and the actual diagonal-block subgroup. -/
theorem elementary_image_eq_diagonal :
    (elementary (Dᶜ : Set I) A).map (unitInclusion D) =
      (ElementaryBlockColumns.diagonal (A := A) D).map (elementary I A).subtype := by
  change (Subgroup.closure {g | ∃ (i j : (Dᶜ : Set I)) (hij : i ≠ j) (a : A),
    g = transvectionUnit i j hij a}).map (unitInclusion D) =
    (Subgroup.closure {g | ∃ (i j : I) (hij : i ≠ j) (_ : i ∉ D) (_ : j ∉ D) (a : A),
      g = root i j hij a}).map (elementary I A).subtype
  rw [MonoidHom.map_closure, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, j, hij, a, rfl⟩, rfl⟩
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    exact ⟨root i.val j.val hne a, ⟨i.val, j.val, hne, i.property, j.property, a, rfl⟩,
      (unitInclusion_root D i j hij a).symm⟩
  · rintro ⟨_, ⟨i, j, hij, hi, hj, a, rfl⟩, rfl⟩
    let i' : (Dᶜ : Set I) := ⟨i, hi⟩
    let j' : (Dᶜ : Set I) := ⟨j, hj⟩
    have hne : i' ≠ j' := fun h => hij (congrArg Subtype.val h)
    exact ⟨transvectionUnit i' j' hne a, ⟨i', j', hne, a, rfl⟩,
      unitInclusion_root D i' j' hne a⟩

theorem unitInclusion_mem_elementary {M : (Matrix (Dᶜ : Set I) (Dᶜ : Set I) A)ˣ}
    (hM : M ∈ elementary (Dᶜ : Set I) A) : unitInclusion D M ∈ elementary I A := by
  have h : unitInclusion D M ∈ (elementary (Dᶜ : Set I) A).map (unitInclusion D) :=
    ⟨M, hM, rfl⟩
  rw [elementary_image_eq_diagonal] at h
  obtain ⟨g, _, hg⟩ := h
  rw [← hg]
  exact g.property

def elementaryInclusion : elementary (Dᶜ : Set I) A →* elementary I A where
  toFun M := ⟨unitInclusion D M.val, unitInclusion_mem_elementary D M.property⟩
  map_one' := Subtype.ext ((unitInclusion D).map_one)
  map_mul' M N := Subtype.ext ((unitInclusion D).map_mul M.val N.val)

theorem elementaryInclusion_injective : Function.Injective (elementaryInclusion (A := A) D) := by
  intro M N h
  exact Subtype.ext (unitInclusion_injective D (congrArg Subtype.val h))

theorem elementaryInclusion_range :
    (elementaryInclusion (A := A) D).range = ElementaryBlockColumns.diagonal D := by
  ext g
  constructor
  · rintro ⟨M, rfl⟩
    have h : unitInclusion D M.val ∈ (elementary (Dᶜ : Set I) A).map (unitInclusion D) :=
      ⟨M.val, M.property, rfl⟩
    rw [elementary_image_eq_diagonal] at h
    obtain ⟨x, hx, he⟩ := h
    exact (show x = elementaryInclusion D M from Subtype.ext he) ▸ hx
  · intro hg
    have h : g.val ∈ (ElementaryBlockColumns.diagonal D).map (elementary I A).subtype :=
      ⟨g, hg, rfl⟩
    rw [← elementary_image_eq_diagonal] at h
    obtain ⟨M, hM, he⟩ := h
    exact ⟨⟨M, hM⟩, Subtype.ext he⟩

end Papers.LowTotalDegree.BCSHalting.ElementaryDiagonalBlock
