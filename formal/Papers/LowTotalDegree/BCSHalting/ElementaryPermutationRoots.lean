module

public import Papers.LowTotalDegree.BCSHalting.CorrectedCodeMatrixAction
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! Actual permutation matrices inside the characteristic-two elementary
group and exact conjugation of each elementary root. The orientation
acts on columns on the left, as in the manuscript. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryPermutationRoots

open Matrix CorrectedCodeMatrixAction FiniteMatrixSpecialization

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A]

def permUnits : Equiv.Perm I →* (Matrix I I A)ˣ := Matrix.permMatrixHom.toHomUnits

theorem permUnits_val (σ : Equiv.Perm I) :
    (permUnits (A := A) σ).val = (σ⁻¹).permMatrix A := rfl

theorem permUnits_conj_root (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A) :
    permUnits (A := A) σ * transvectionUnit i j hij a * (permUnits σ)⁻¹ =
      transvectionUnit (σ i) (σ j) (σ.injective.ne hij) a := by
  rw [← (permUnits (A := A)).map_inv]
  apply Units.ext
  change ((σ⁻¹).permMatrix A * (1 + Matrix.single i j a)) * (σ⁻¹)⁻¹.permMatrix A =
    1 + Matrix.single (σ i) (σ j) a
  rw [inv_inv]
  change (((σ⁻¹).toPEquiv.toMatrix : Matrix I I A) * _) * σ.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  simp only [Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, of_apply]
  change ((if σ.symm x = σ.symm y then 1 else 0) +
      if i = σ.symm x ∧ j = σ.symm y then a else 0) =
    (if x = y then 1 else 0) + if σ i = x ∧ σ j = y then a else 0
  simp only [σ.eq_symm_apply, Equiv.apply_symm_apply]

variable [CharP A 2]

/-- In characteristic two a swap is the usual word of three
off-diagonal elementary matrices. -/
theorem swap_eq_roots (i j : I) (hij : i ≠ j) :
    permUnits (A := A) (Equiv.swap i j) =
      transvectionUnit i j hij 1 * transvectionUnit j i hij.symm 1 *
        transvectionUnit i j hij 1 := by
  apply Units.ext
  change ((Equiv.swap i j : Equiv.Perm I)⁻¹).permMatrix A =
    (1 + Matrix.single i j 1) * (1 + Matrix.single j i 1) * (1 + Matrix.single i j 1)
  have hTwo : (1 : A) + 1 = 0 := by
    rw [one_add_one_eq_two]
    exact CharP.cast_eq_zero A 2
  have hSq : Matrix.single i j (1 : A) * Matrix.single i j 1 = 0 :=
    Matrix.single_mul_single_of_ne 1 i j i hij.symm 1
  have hAdd : Matrix.single i j (1 : A) + Matrix.single i j 1 = 0 := by
    rw [← Matrix.single_add, hTwo, Matrix.single_zero]
  have hWord :
      (1 + Matrix.single i j (1 : A)) * (1 + Matrix.single j i 1) * (1 + Matrix.single i j 1) =
        1 + Matrix.single i j 1 + Matrix.single j i 1 + Matrix.single i i 1 +
          Matrix.single j j 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
      hSq, add_zero]
    calc
      _ = ((1 : Matrix I I A) + Matrix.single i j 1 + Matrix.single j i 1 + Matrix.single i i 1 +
          Matrix.single j j 1) + (Matrix.single i j 1 + Matrix.single i j 1) := by abel
      _ = _ := by rw [hAdd, add_zero]
  rw [hWord]
  ext x y
  simp only [Equiv.Perm.inv_def, Equiv.symm_swap, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply]
  by_cases hxi : i = x
  · subst x
    simp only [Equiv.swap_apply_left]
    by_cases hyi : i = y
    · subst y
      simp [hij.symm, hTwo]
    · simp [hyi, hij.symm]
  · by_cases hxj : j = x
    · subst x
      simp only [Equiv.swap_apply_right]
      by_cases hyj : j = y
      · subst y
        simp [hij, hTwo]
      · simp [hij, hyj]
    · simp only [Equiv.swap_apply_of_ne_of_ne (Ne.symm hxi) (Ne.symm hxj)]
      simp [hxi, hxj]

theorem permUnits_mem_elementary (σ : Equiv.Perm I) :
    permUnits (A := A) σ ∈ elementary I A := by
  refine σ.swap_induction_on (by rw [map_one]; exact Subgroup.one_mem _) ?_
  intro τ i j hij hτ
  rw [map_mul, swap_eq_roots i j hij]
  exact Subgroup.mul_mem _ ((root i j hij (1 : A) * root j i hij.symm 1 * root i j hij 1).property)
    hτ

/-- The binary permutation subgroup included in the actual elementary
matrix group, with no hypothesis that the coefficient ring is commutative. -/
def permutation : Equiv.Perm I →* elementary I A where
  toFun σ := ⟨permUnits σ, permUnits_mem_elementary σ⟩
  map_one' := Subtype.ext ((permUnits (A := A)).map_one)
  map_mul' σ τ := Subtype.ext ((permUnits (A := A)).map_mul σ τ)

theorem permutation_conj_root (σ : Equiv.Perm I) (i j : I) (hij : i ≠ j) (a : A) :
    permutation (A := A) σ * root i j hij a * (permutation σ)⁻¹ =
      root (σ i) (σ j) (σ.injective.ne hij) a :=
  Subtype.ext (permUnits_conj_root σ i j hij a)

end Papers.LowTotalDegree.BCSHalting.ElementaryPermutationRoots
