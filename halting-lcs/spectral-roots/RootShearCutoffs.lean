import WordCutoff
import RelativeShearBudget
import Mathlib.Tactic

/-! Coordinate the actual Steinberg shears with finite cylinders, and
localize an arbitrary requested coefficient to a finite generator span. -/

noncomputable section

namespace HaltingLCS.SpectralRoots.RootShearCutoffs

open WordCutoff RootSystem
open Papers.LowTotalDegree.BCSHalting.HilbertSubgroupProjection

variable {I A G : Type} [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [Group G] [RootSystem I A G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [CharP A 2] in
theorem exists_finite_generators (D : Submodule (ZMod 2) A) (h₁ : (1 : A) ∈ D)
    (x : A) (hx : x ∈ Algebra.adjoin (ZMod 2) (D : Set A)) :
    ∃ E : Submodule (ZMod 2) A, E ≤ D ∧ (1 : A) ∈ E ∧ Finite E ∧
      x ∈ Algebra.adjoin (ZMod 2) (E : Set A) := by
  classical
  have h : ∃ S : Finset A, (↑S : Set A) ⊆ D ∧
      x ∈ Algebra.adjoin (ZMod 2) (↑S : Set A) := by
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      exact ⟨{a}, by simpa using ha, Algebra.subset_adjoin (by simp)⟩
    | algebraMap c => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ _⟩
    | add a b _ _ ha hb =>
      obtain ⟨S,hS,ha⟩ := ha
      obtain ⟨T,hT,hb⟩ := hb
      refine ⟨S ∪ T, by simpa using Set.union_subset hS hT, ?_⟩
      exact Subalgebra.add_mem _ (Algebra.adjoin_mono (by simp) ha)
        (Algebra.adjoin_mono (by simp) hb)
    | mul a b _ _ ha hb =>
      obtain ⟨S,hS,ha⟩ := ha
      obtain ⟨T,hT,hb⟩ := hb
      refine ⟨S ∪ T, by simpa using Set.union_subset hS hT, ?_⟩
      exact Subalgebra.mul_mem _ (Algebra.adjoin_mono (by simp) ha)
        (Algebra.adjoin_mono (by simp) hb)
  obtain ⟨S,hS,hx⟩ := h
  let E := Submodule.span (ZMod 2) (↑(insert 1 S) : Set A)
  have hE : E ≤ D := Submodule.span_le.mpr (by
    rw [Finset.coe_insert]
    exact Set.insert_subset h₁ hS)
  refine ⟨E,hE,Submodule.subset_span (by simp),?_,?_⟩
  · let _ : FiniteDimensional (ZMod 2) E := FiniteDimensional.span_finset (ZMod 2) (insert 1 S)
    exact finite_of_module E
  · exact Algebra.adjoin_mono (fun _ ha => Submodule.subset_span (by simp [ha])) hx

variable (i k j : I) (hi : i ≠ j) (hk : k ≠ j) (hik : i ≠ k)
variable (D : Submodule (ZMod 2) A)

abbrev column : Multiplicative (A × A) →* G := twoColumn i k j hi hk

abbrev translationRootGroup : Subgroup G := fullTranslation D (column i k j hi hk)

def shearRoot (o : Bool) (a : A) : G :=
  if o then root k i hik.symm a else root i k hik a

omit [Algebra (ZMod 2) A] in
theorem root_mul_self (l m : I) (h : l ≠ m) (a : A) :
    (root l m h a : G) * root l m h a = 1 := by
  rw [← root_add,CharTwo.add_self_eq_zero,root_zero]

omit [Algebra (ZMod 2) A] in
theorem shear_mul_self (o : Bool) (a : A) :
    (shearRoot i k hik o a : G) * shearRoot i k hik o a = 1 := by
  cases o <;> exact root_mul_self ..

omit [Algebra (ZMod 2) A] in
theorem shear_inv (o : Bool) (a : A) :
    (shearRoot i k hik o a : G)⁻¹ = shearRoot i k hik o a :=
  (eq_inv_of_mul_eq_one_right (shear_mul_self i k hik o a)).symm

def shearParam (o : Bool) (a : A) (b : A × A) : A × A :=
  if o then (b.1,b.2+a*b.1) else (b.1+a*b.2,b.2)

omit [CharP A 2] [Algebra (ZMod 2) A] in
theorem shear_conj (o : Bool) (a : A) (b : A × A) :
    (shearRoot i k hik o a : G) * column i k j hi hk (Multiplicative.ofAdd b) *
      (shearRoot i k hik o a)⁻¹ =
      column i k j hi hk (Multiplicative.ofAdd (shearParam o a b)) := by
  cases o
  · exact shear_first i k j hi hk hik a b.1 b.2
  · exact shear_second i k j hi hk hik a b.1 b.2

theorem shear_normalizes (o : Bool) (a : D) :
    (shearRoot i k hik o a.val : G) ∈
      Subgroup.normalizer (translationRootGroup i k j hi hk D : Set G) := by
  let N := translationRootGroup (G := G) i k j hi hk D
  let s := shearRoot (G := G) i k hik o a.val
  have hSa : ∀ g ∈ N, s * g * s⁻¹ ∈ N := by
    rintro _ ⟨b,rfl⟩
    change s * column i k j hi hk (Multiplicative.ofAdd (b.toAdd.1.val,b.toAdd.2.val)) * s⁻¹ ∈ N
    rw [show s = shearRoot i k hik o a.val from rfl, shear_conj]
    have ha := Algebra.subset_adjoin (R := ZMod 2) a.property
    cases o
    · let x : Algebra.adjoin (ZMod 2) (D : Set A) := ⟨a.val,ha⟩
      exact ⟨Multiplicative.ofAdd (b.toAdd.1 + x*b.toAdd.2,b.toAdd.2),rfl⟩
    · let x : Algebra.adjoin (ZMod 2) (D : Set A) := ⟨a.val,ha⟩
      exact ⟨Multiplicative.ofAdd (b.toAdd.1,b.toAdd.2+x*b.toAdd.1),rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨hSa g,fun hg => ?_⟩
  have hh := hSa (s*g*s⁻¹) hg
  have hInv : s⁻¹ = s := shear_inv i k hik o a.val
  have he : s * (s * g * s⁻¹) * s⁻¹ = g := by
    calc
      _ = s * (s * g * s⁻¹) * (s⁻¹)⁻¹ := by
        congr 1
        simpa only [inv_inv] using hInv
      _ = s * (s⁻¹ * g * s⁻¹) * (s⁻¹)⁻¹ := by rw [hInv]
      _ = g := by group
  rwa [he] at hh

omit [CharP A 2] in
theorem first_translation_mem {a : A} (ha : a ∈ Algebra.adjoin (ZMod 2) (D : Set A)) :
    (root i j hi a : G) ∈ translationRootGroup i k j hi hk D := by
  refine ⟨Multiplicative.ofAdd (⟨a,ha⟩,0),?_⟩
  change root i j hi a * root k j hk (0 : A) = root i j hi a
  rw [root_zero,mul_one]

omit [CharP A 2] in
theorem second_translation_mem {a : A} (ha : a ∈ Algebra.adjoin (ZMod 2) (D : Set A)) :
    (root k j hk a : G) ∈ translationRootGroup i k j hi hk D := by
  refine ⟨Multiplicative.ofAdd (0,⟨a,ha⟩),?_⟩
  change root i j hi (0 : A) * root k j hk a = root k j hk a
  rw [root_zero,one_mul]

def tests : Set G :=
  Set.range (fun p : Bool × D => shearRoot i k hik p.1 p.2.val) ∪
    {root i j hi (1 : A), root k j hk (1 : A)}

theorem tests_normalize :
    tests (G := G) i k j hi hk hik D ⊆
      Subgroup.normalizer (translationRootGroup i k j hi hk D : Set G) := by
  intro g hg
  rcases hg with ⟨⟨o,a⟩,rfl⟩ | hg
  · exact shear_normalizes i k j hi hk hik D o a
  · rcases hg with h | h
    · exact Subgroup.le_normalizer (h ▸ first_translation_mem i k j hi hk D (Subalgebra.one_mem _))
    · exact Subgroup.le_normalizer (h ▸ second_translation_mem i k j hi hk D (Subalgebra.one_mem _))

end HaltingLCS.SpectralRoots.RootShearCutoffs
