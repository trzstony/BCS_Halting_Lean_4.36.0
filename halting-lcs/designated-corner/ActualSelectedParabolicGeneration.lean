import GermFirstBlock
import ActualSelectedGroupCenter

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Generation in the exact quotient after corner compression. The
original first-degree roots generate the full P and H root groups
separately; the H multiplication path stays inside H through the
middle block. No extra root or enlarged selected corner is used. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCSExtendSplits
open HaltingLCS.AuxiliaryGap.Parabolic
open ParabolicFromExtension (color)

noncomputable section

section General

variable {I A G : Type} [Group G] [Ring A] [Algebra (ZMod 2) A]
variable (c : I → Fin 3) [OrderedRoots I A G c]

def coefficientRootSet (ok : I → I → Prop) (S : Set A) : Set G :=
  {g | ∃ (i j : I) (hij : i ≠ j) (a : A), ok i j ∧ a ∈ S ∧ g = root i j hij a}

abbrev coefficientRootGroup (ok : I → I → Prop) (S : Set A) : Subgroup G :=
  Subgroup.closure (coefficientRootSet c ok S)

theorem coefficient_root_mem (ok : I → I → Prop) (S : Set A)
    {i j : I} (hij : i ≠ j) (h : ok i j) {a : A} (ha : a ∈ S) :
    (root i j hij a : G) ∈ coefficientRootGroup c ok S :=
  Subgroup.subset_closure ⟨i,j,hij,a,h,ha,rfl⟩

/-- First-degree coefficients which contain one and generate the algebra
generate all roots of an allowed geometry closed under a spare path. -/
theorem coefficient_root_group_eq_all (ok : I → I → Prop) (S : Set A)
    (hOne : 1 ∈ S) (hGen : Algebra.adjoin (ZMod 2) S = ⊤)
    (hVia : ∀ i j, i ≠ j → ok i j →
      ∃ k, i ≠ k ∧ k ≠ j ∧ ok i k ∧ ok k j ∧ c i ≤ c k ∧ c k ≤ c j) :
    coefficientRootGroup c ok S = coefficientRootGroup c ok (Set.univ : Set A) := by
  let H := coefficientRootGroup c ok S
  have hAll (a : A) : ∀ i j (hij : i ≠ j), ok i j → (root i j hij a : G) ∈ H := by
    have ha : a ∈ Algebra.adjoin (ZMod 2) S := by rw [hGen]; simp
    refine Algebra.adjoin_induction (p := fun b _ => ∀ i j (hij : i ≠ j), ok i j →
      (root i j hij b : G) ∈ H) ?_ ?_ ?_ ?_ ha
    · exact fun b hb i j hij h => coefficient_root_mem c ok S hij h hb
    · intro z i j hij h
      have hz : z = 0 ∨ z = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) z
      rcases hz with rfl | rfl
      · rw [map_zero, root_zero]
        exact H.one_mem
      · rw [map_one]
        exact coefficient_root_mem c ok S hij h hOne
    · intro a b _ _ ha hb i j hij h
      rw [root_add]
      exact H.mul_mem (ha i j hij h) (hb i j hij h)
    · intro a b _ _ ha hb i j hij h
      obtain ⟨k,hik,hkj,hik',hkj',hcik,hckj⟩ := hVia i j hij h
      rw [← root_chain hik hkj hij hcik hckj]
      exact H.mul_mem (H.mul_mem (H.mul_mem (ha i k hik hik') (hb k j hkj hkj'))
        (H.inv_mem (ha i k hik hik'))) (H.inv_mem (hb k j hkj hkj'))
  apply le_antisymm
  · apply Subgroup.closure_mono
    rintro g ⟨i,j,hij,a,h,_,hg⟩
    exact ⟨i,j,hij,a,h,Set.mem_univ _,hg⟩
  · apply (Subgroup.closure_le _).2
    rintro g ⟨i,j,hij,a,h,_,rfl⟩
    exact hAll a i j hij h

end General

section Actual

variable {r : ℕ} {A G : Type} [Group G] [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [OrderedRoots (Index r) A G (@color r)]

def PPair (i j : Index r) : Prop := color i = 0 ∧ color j = 0

abbrev selectedPGroup (S : Set A) := coefficientRootGroup (G := G) (@color r) PPair S
abbrev selectedHGroup (S : Set A) := coefficientRootGroup (G := G) (@color r) GermRootCoordinates.HPair S

theorem middle_spare_path (hr : 4 < r) {i j : Index r} (h : GermRootCoordinates.HPair i j) :
    ∃ k, i ≠ k ∧ k ≠ j ∧ GermRootCoordinates.HPair i k ∧ GermRootCoordinates.HPair k j ∧
      color i ≤ color k ∧ color k ≤ color j := by
  let a : Index r := Sum.inr (Sum.inl (0 : Fin 6))
  let b : Index r := Sum.inr (Sum.inl (1 : Fin 6))
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨k,hk,hki,hkj,_,_⟩ := (manuscriptGeometry r hr).spare a b hab le_rfl i j i j
  have hc : color k = 1 := Fin.ext hk
  refine ⟨k,hki.symm,hkj,?_⟩
  rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    simp [GermRootCoordinates.HPair,hi,hj,hc]

theorem first_spare_path (hr : 4 < r) {i j : Index r} (hij : i ≠ j) (h : PPair i j) :
    ∃ k, i ≠ k ∧ k ≠ j ∧ PPair i k ∧ PPair k j ∧
      color i ≤ color k ∧ color k ≤ color j := by
  rcases h with ⟨hi,hj⟩
  have hh : (manuscriptGeometry r hr).block i ≤ (manuscriptGeometry r hr).block j :=
    (hi.trans hj.symm).le
  obtain ⟨k,hk,hki,hkj,_,_⟩ := (manuscriptGeometry r hr).spare i j hij hh i j i j
  have hc : color k = 0 := Fin.ext hk |>.trans hi
  refine ⟨k,hki.symm,hkj,?_⟩
  simp [PPair,hi,hj,hc]

theorem all_first_roots_eq_P :
    selectedPGroup (G := G) (r := r) (Set.univ : Set A) = block (G := G) (A := A) (@color r) 0 0 := by
  unfold selectedPGroup Parabolic.block
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨i,j,hij,a,h,_,he⟩
    exact ⟨i,j,hij,a,h.1,h.2,he⟩
  · rintro ⟨i,j,hij,a,hi,hj,he⟩
    exact ⟨i,j,hij,a,⟨hi,hj⟩,Set.mem_univ _,he⟩

theorem all_H_roots_eq_H :
    selectedHGroup (G := G) (r := r) (Set.univ : Set A) = triangular (G := G) (A := A) (@color r) := by
  let j : Index r := Sum.inr (Sum.inl (0 : Fin 6))
  have hj : color j = 1 := rfl
  rw [triangular_eq_all_three (@color r) j hj]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,j,hij,a,h,_,rfl⟩
    rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact Subgroup.mem_sup_left (root_mem_block (@color r) hij hi hj a)
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_sup_left
        (root_mem_block (@color r) hij hi hj a)))
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_sup_right
        (root_mem_block (@color r) hij hi hj a)))
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (root_mem_block (@color r) hij hi hj a))
  · have hb (u v : Fin 3) (hb : ∀ i j : Index r, color i = u → color j = v →
        GermRootCoordinates.HPair i j) :
        block (G := G) (A := A) (@color r) u v ≤ selectedHGroup (G := G) (r := r) (Set.univ : Set A) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,j,hij,a,hi,hj,rfl⟩
      exact coefficient_root_mem (@color r) GermRootCoordinates.HPair Set.univ hij
        (hb i j hi hj) (Set.mem_univ _)
    apply sup_le
    · exact hb 1 1 (fun _ _ hi hj => Or.inl ⟨hi,hj⟩)
    · apply sup_le
      · exact sup_le (hb 0 1 (fun _ _ hi hj => Or.inr (Or.inl ⟨hi,hj⟩)))
          (hb 1 2 (fun _ _ hi hj => Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))))
      · exact hb 0 2 (fun _ _ hi hj => Or.inr (Or.inr (Or.inr ⟨hi,hj⟩)))

theorem selected_original_P_eq_block (hr : 4 < r) (S : Set A) (hOne : 1 ∈ S)
    (hGen : Algebra.adjoin (ZMod 2) S = ⊤) :
    selectedPGroup (G := G) (r := r) S = block (G := G) (A := A) (@color r) 0 0 := by
  exact (coefficient_root_group_eq_all (@color r) PPair S hOne hGen
    (fun _ _ hij h => first_spare_path hr hij h)).trans all_first_roots_eq_P

theorem selected_original_H_eq_triangular (hr : 4 < r) (S : Set A) (hOne : 1 ∈ S)
    (hGen : Algebra.adjoin (ZMod 2) S = ⊤) :
    selectedHGroup (G := G) (r := r) S = triangular (G := G) (A := A) (@color r) := by
  exact (coefficient_root_group_eq_all (@color r) GermRootCoordinates.HPair S hOne hGen
    (fun _ _ _ h => middle_spare_path hr h)).trans all_H_roots_eq_H

end Actual

end
end HaltingLCS.ActualSelectedBlock
