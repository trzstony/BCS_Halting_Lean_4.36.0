import SteinbergRoots
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-! The actual group on the stated Steinberg presentation. Its abstract
RootSystem instance uses exactly the defining relations. -/

namespace HaltingLCS.SpectralRoots.SteinbergPresentation



variable {I A : Type} [Ring A]

structure Letter (I A : Type) where
  row : I
  col : I
  off : row ≠ col
  coeff : A

def letter (i j : I) (hij : i ≠ j) (a : A) : FreeGroup (Letter I A) :=
  FreeGroup.of ⟨i,j,hij,a⟩

inductive Relation : FreeGroup (Letter I A) → Prop
  | add (i j : I) (h : i ≠ j) (a b : A) :
      Relation (letter i j h (a+b) * (letter i j h a * letter i j h b)⁻¹)
  | separated (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
      (a b : A) : Relation (Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (letter i j hij a) (letter k l hkl b))
  | chain (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : A) :
      Relation (Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (letter i j hij a) (letter j k hjk b) * (letter i k hik (a*b))⁻¹)

def relators (I A : Type) [Ring A] : Set (FreeGroup (Letter I A)) := {r | Relation r}

abbrev Steinberg (I A : Type) [Ring A] := PresentedGroup (relators I A)

def gen (i j : I) (hij : i ≠ j) (a : A) : Steinberg I A := PresentedGroup.of ⟨i,j,hij,a⟩

theorem gen_add (i j : I) (hij : i ≠ j) (a b : A) :
    gen i j hij (a+b) = gen i j hij a * gen i j hij b := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (show letter i j hij (a+b) * (letter i j hij a * letter i j hij b)⁻¹ ∈ relators I A
      from Relation.add i j hij a b)
  simpa only [gen, PresentedGroup.of, letter, map_mul] using h

instance : RootSystem I A (Steinberg I A) where
  root := gen
  root_add := gen_add
  root_zero i j hij := by
    have h := gen_add i j hij (0 : A) 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one (gen i j hij (0 : A))).symm)
  root_commute i j k l hij hkl hjk hli a b := by
    have h := PresentedGroup.one_of_mem
      (show Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (letter i j hij a) (letter k l hkl b) ∈ relators I A
        from Relation.separated i j k l hij hkl hjk hli a b)
    have he : Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (gen i j hij a) (gen k l hkl b) = 1 := by
      simpa only [Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator, map_mul, map_inv, gen, PresentedGroup.of, letter] using h
    change gen i j hij a * gen k l hkl b = gen k l hkl b * gen i j hij a
    calc
      _ = Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (gen i j hij a) (gen k l hkl b) *
          (gen k l hkl b * gen i j hij a) := by unfold Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator; group
      _ = _ := by rw [he, one_mul]
  root_chain i j k hij hjk hik a b := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (show Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator (letter i j hij a) (letter j k hjk b) * (letter i k hik (a*b))⁻¹ ∈
        relators I A from Relation.chain i j k hij hjk hik a b)
    simpa only [Papers.LowTotalDegree.BCSHalting.EJClassTwoAngle.commutator, map_mul, map_inv, gen, PresentedGroup.of, letter] using h
  generates := by
    have h : {g : Steinberg I A | ∃ (i j : I) (hij : i ≠ j) (a : A), g = gen i j hij a} =
        Set.range PresentedGroup.of := by
      ext g
      constructor
      · rintro ⟨i,j,hij,a,rfl⟩
        exact ⟨⟨i,j,hij,a⟩,rfl⟩
      · rintro ⟨⟨i,j,hij,a⟩,rfl⟩
        exact ⟨i,j,hij,a,rfl⟩
    change Subgroup.closure {g : Steinberg I A |
      ∃ (i j : I) (hij : i ≠ j) (a : A), g = gen i j hij a} = ⊤
    rw [h, PresentedGroup.closure_range_of]

end HaltingLCS.SpectralRoots.SteinbergPresentation
