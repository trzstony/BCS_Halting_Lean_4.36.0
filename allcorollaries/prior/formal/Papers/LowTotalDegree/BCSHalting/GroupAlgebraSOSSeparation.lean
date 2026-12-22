module

public import Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSOrderUnit
public import Papers.LowTotalDegree.BCSHalting.OrderUnitRieszSeparation
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-! Algebraic separation for the exact group-algebra SOS candidate in §6.
The augmentation is the counit of the group algebra, and the defect
summands (1-g)* (1-g) have zero augmentation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSSeparation

open ComplexGroupAlgebraStar GroupAlgebraSOSOrderUnit
open scoped ComplexGroupAlgebraStar BigOperators

variable {G : Type} [Group G]

noncomputable def augAlg : Alg G →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ G 1

@[simp] theorem aug_ofGroup (g : G) : augAlg (ofGroup g) = 1 := by
  exact MonoidAlgebra.lift_of (1 : G →* ℂ) g

theorem aug_star (x : Alg G) : augAlg (star x) = star (augAlg x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change augAlg (star (ofGroup g)) = star (augAlg (ofGroup g))
    rw [star_ofGroup, aug_ofGroup, aug_ofGroup, star_one]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]
  | smul c x hx => simp only [star_smul, map_smul, hx]

theorem aug_gram (x : Alg G) : augAlg (gram x) = ((‖augAlg x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram, map_mul, aug_star, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

def augmentation : Hermitian G →ₗ[ℝ] ℝ :=
  Complex.reLm.comp
    ((augAlg.toLinearMap.restrictScalars ℝ).comp (selfAdjoint.submodule ℝ (Alg G)).subtype)

@[simp] theorem augmentation_apply (x : Hermitian G) : augmentation x = (augAlg x.val).re := rfl

@[simp] theorem augmentation_identity : augmentation (identity : Hermitian G) = 1 := by
  simp [identity]

theorem aug_nonneg_of_sos {x : Alg G} (h : IsSOS x) : 0 ≤ (augAlg x).re := by
  obtain ⟨l, he, _⟩ := h
  have aux (l' : List (Alg G)) : 0 ≤ (augAlg ((l'.map gram).sum)).re := by
    induction l' with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, Complex.add_re, aug_gram, Complex.ofReal_re]
      exact add_nonneg (sq_nonneg _) ih
  rw [← he]
  exact aux l

theorem augmentation_nonneg (x : Hermitian G) (h : x ∈ cone) : 0 ≤ augmentation x :=
  aug_nonneg_of_sos h

theorem identity_mem_cone : (identity : Hermitian G) ∈ cone :=
  GroupAlgebraSOSOrderUnit.one (Set.mem_univ _)

theorem separator_of_not_sos (x : Hermitian G) (haug : 0 ≤ augmentation x)
    (h : ¬ IsSOS x.val) :
    ∃ f : Hermitian G →ₗ[ℝ] ℝ, f identity = 1 ∧ f x = 0 ∧ ∀ a ∈ cone, 0 ≤ f a := by
  refine OrderUnitRieszSeparation.separate cone identity x augmentation identity_mem_cone
    augmentation_identity haug augmentation_nonneg h ?_
  intro a
  obtain ⟨c, _, hc, _⟩ := orderUnit a
  exact ⟨c, hc⟩

/-- The exact group-algebra form of the squared displacement of g. -/
def defect (g : G) : Hermitian G :=
  ⟨gram (1 - ofGroup g), by
    change star (gram (1 - ofGroup g)) = gram (1 - ofGroup g)
    rw [gram, star_mul, star_star]⟩

@[simp] theorem augmentation_defect (g : G) : augmentation (defect g) = 0 := by
  change (augAlg (gram (1 - ofGroup g))).re = 0
  rw [aug_gram]
  simp

/-- The candidate C times the generator energy, minus the target defect,
plus half the requested perturbation budget. -/
def candidate {J : Type} [Fintype J] (s : J → G) (g : G) (C β : ℝ) : Hermitian G :=
  C • (∑ j, defect (s j)) - defect g + (β / 2) • identity

@[simp] theorem augmentation_candidate {J : Type} [Fintype J]
    (s : J → G) (g : G) (C β : ℝ) : augmentation (candidate s g C β) = β / 2 := by
  simp only [candidate, map_add, map_sub, map_smul, map_sum, augmentation_defect,
    augmentation_identity, Finset.sum_const_zero, smul_eq_mul, mul_zero, sub_zero, zero_add,
    mul_one]

theorem candidate_separator {J : Type} [Fintype J]
    (s : J → G) (g : G) (C β : ℝ) (hβ : 0 ≤ β) (h : ¬ IsSOS (candidate s g C β).val) :
    ∃ f : Hermitian G →ₗ[ℝ] ℝ,
      f identity = 1 ∧ f (candidate s g C β) = 0 ∧ ∀ a ∈ cone, 0 ≤ f a := by
  exact separator_of_not_sos _ (by rw [augmentation_candidate]; positivity) h

end Papers.LowTotalDegree.BCSHalting.GroupAlgebraSOSSeparation
