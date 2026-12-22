module

public import Papers.LowTotalDegree.BCSHalting.ElementaryBlockColumns
public import Papers.LowTotalDegree.BCSHalting.ElementaryPermutationRoots
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic

/-! Pointwise coordinate stabilizers and the covariance of the actual
root-generated coordinate subgroups under permutation of columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ElementaryBlockPermutations

open CorrectedCodeMatrixAction ElementaryPermutationRoots ElementaryBlockColumns

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]

omit [CharP A 2] in
theorem diagonal_root_mem {D : Set I} {i j : I}
    (hij : i ≠ j) (hi : i ∉ D) (hj : j ∉ D) (a : A) :
    root i j hij a ∈ diagonal D := Subgroup.subset_closure ⟨i, j, hij, hi, hj, a, rfl⟩

theorem perm_swap_in_diagonal {D : Set I} {i j : I} (hij : i ≠ j)
    (hi : i ∉ D) (hj : j ∉ D) :
    permutation (A := A) (Equiv.swap i j) ∈ diagonal D := by
  have he : permutation (A := A) (Equiv.swap i j) =
      root i j hij 1 * root j i hij.symm 1 * root i j hij 1 := Subtype.ext (swap_eq_roots i j hij)
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagonal_root_mem hij hi hj 1)
    (diagonal_root_mem hij.symm hj hi 1)) (diagonal_root_mem hij hi hj 1)

/-- Complement-supported permutations sit in the actual complementary
elementary block. -/
theorem perm_subtype_in_diagonal (D : Set I) [DecidablePred (· ∉ D)]
    (σ : Equiv.Perm {i : I // i ∉ D}) :
    permutation (A := A) (Equiv.Perm.ofSubtype σ) ∈ diagonal D := by
  refine σ.swap_induction_on ?_ ?_
  · rw [map_one, map_one]
    exact Subgroup.one_mem _
  · intro τ i j hij hτ
    rw [map_mul, map_mul, Equiv.Perm.ofSubtype_swap_eq]
    exact Subgroup.mul_mem _ (perm_swap_in_diagonal (fun h => hij (Subtype.ext h)) i.2 j.2) hτ

/-- A permutation fixing a coordinate span pointwise belongs to its
root-generated coordinate stabilizer. -/
theorem perm_pointwise_mem_outside (D : Set I) (σ : Equiv.Perm I)
    (h : ∀ i ∈ D, σ i = i) : permutation (A := A) σ ∈ outside D := by
  classical
  have hRestrict (i : I) : σ i ∉ D ↔ i ∉ D := by
    constructor
    · intro hi hi'
      exact hi (by rw [h i hi']; exact hi')
    · intro hi hp
      have he : σ i = i := σ.injective (h (σ i) hp)
      exact hi (he ▸ hp)
  have he : Equiv.Perm.ofSubtype (σ.subtypePerm (p := fun i => i ∉ D) hRestrict) = σ := by
    apply Equiv.Perm.ofSubtype_subtypePerm
    intro i hi hm
    exact hi (h i hm)
  have hDiag := perm_subtype_in_diagonal (A := A) D (σ.subtypePerm (p := fun i => i ∉ D) hRestrict)
  rw [he] at hDiag
  rw [outside_eq_sup]
  exact (le_sup_left : diagonal D ≤ diagonal D ⊔ upper D) hDiag

/-- Conjugating a root subgroup by a permutation gives the coordinate
subgroup of exactly the image span. -/
theorem outside_map_permutation (D : Set I) (σ : Equiv.Perm I) :
    (outside (A := A) D).map (MulAut.conj (permutation (A := A) σ)).toMonoidHom =
      outside (A := A) (σ '' D) := by
  unfold outside
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, j, hij, hj, a, rfl⟩, rfl⟩
    refine ⟨σ i, σ j, σ.injective.ne hij, ?_, a, ?_⟩
    · rintro ⟨y, hy, hyj⟩
      exact hj (σ.injective hyj ▸ hy)
    · exact permutation_conj_root σ i j hij a
  · rintro ⟨i, j, hij, hj, a, rfl⟩
    have hpre : σ.symm j ∉ D := fun hg => hj ⟨σ.symm j, hg, σ.apply_symm_apply j⟩
    have hpre' : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
    refine ⟨root (σ.symm i) (σ.symm j) hpre' a,
      ⟨σ.symm i, σ.symm j, hpre', hpre, a, rfl⟩, ?_⟩
    change permutation σ * root (σ.symm i) (σ.symm j) hpre' a * (permutation σ)⁻¹ =
      root i j hij a
    rw [permutation_conj_root]
    congr 1 <;> simp only [Equiv.apply_symm_apply]

end Papers.LowTotalDegree.BCSHalting.ElementaryBlockPermutations
