import ActualSelectedParabolicGroup
import Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! The exact original-generator H+aux subgroup controls the selected
relative commutant and its coordinate signs. -/
namespace HaltingLCS.ActualSelectedBlock

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.AuxiliaryGap.Parabolic
open HaltingLCSExtendSplits
open ParabolicFromExtension (color)
open Filter TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open CenterRankClassInternal CenterRankClassSignLift TracialCenterSignModule
open LocalCenterNormalizer
open scoped Topology

noncomputable section

section Center
variable {r : ℕ} {A K G R : Type} [Group G] [Ring R] [Ring A] [CharP A 2] [Algebra (ZMod 2) A]
variable [OrderedRoots (Index r) A G (@color r)]
variable (S : Set A) (aux : K → G) (η : G →* Rˣ)
local notation "HH" => selectedJointHGroup (r := r) S aux

theorem selected_P_normalizes_actual_commutant
    (C : Subring R) (hC : C = unitCentralizer (Subgroup.map η HH))
    (hr : 4 < r) (hOne : 1 ∈ S) (hGen : Algebra.adjoin (ZMod 2) S = ⊤)
    (hAux : ∀ t (i j : Index r) (hij : i ≠ j) (a : A), PPair i j →
      a ∈ S → Commute (root i j hij a) (aux t))
    (p : G) (hp : p ∈ selectedPGroup (r := r) S) :
    Set.MapsTo (inner (η p)) C C ∧ Set.MapsTo (inner (η p)) (centerIn C) (centerIn C) := by
  have hN : p ∈ Subgroup.normalizer (HH : Set G) :=
    selected_original_P_normalizes_H_aux S aux hr hOne hGen hAux hp
  have hN' : η p ∈ Subgroup.normalizer ((Subgroup.map η HH : Subgroup Rˣ) : Set Rˣ) :=
    Subgroup.le_normalizer_map (H := HH) η ⟨p,hN,rfl⟩
  rw [hC]
  exact ⟨unitCentralizer_normalized (Subgroup.map η HH) ⟨η p,hN'⟩,
    unitCenter_normalized (Subgroup.map η HH) ⟨η p,hN'⟩⟩

theorem spare_column_in_actual_selected_center
    (C : Subring R) (hC : C = unitCentralizer (Subgroup.map η HH))
    (hr : 4 < r) (hOne : 1 ∈ S) (hGen : Algebra.adjoin (ZMod 2) S = ⊤)
    (hAux : ∀ t (i j : Index r) (hij : i ≠ j) (a : A), GermRootCoordinates.HPair i j →
      a ∈ S → Commute (root i j hij a) (aux t))
    (i : Fin r) (a : A) :
    (η (spareColumn i a)).val ∈ centerIn C := by
  obtain ⟨hz,hzC⟩ := spare_column_central_in_H_aux S aux hr hOne hGen hAux i a
  rw [hC]
  apply element_of_group_in_center (Subgroup.map η HH) (η (spareColumn i a)) ⟨_,hz,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  exact congrArg Units.val ((hzC g hg).map η).eq

end Center

section Signs

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (l : Filter ℕ)
variable (n m : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i, CenterMaskedRankModel.Model (n i) (m i) ≃⋆ₐ[ℂ] M dim i)
variable (C : Subring (RingQuotient dim l))

set_option synthInstance.maxHeartbeats 240000 in
/-- Use the exact internal rank model to lift any central involution,
in particular the spare-column element supplied above, to a sign on the
same retained coefficient atoms. -/
theorem selected_center_involution_is_sign
    (hInt : HasInternalRankModel dim n m T l C)
    (g : TracialUnitaryQuotient.GroupQuotient l dim) (hg : g * g = 1)
    (hcenter : (embedUnits dim l g).val ∈ centerIn C) :
    g ∈ signSubgroup dim l (CenterRankClassInternal.A dim n m T) := by
  let x := (embedUnits dim l g).val
  have hInv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  have hx : star x = x := by
    change star (embedUnits dim l g).val = (embedUnits dim l g).val
    rw [embedUnits_star]
    change ((embedUnits dim l g)⁻¹).val = (embedUnits dim l g).val
    rw [← map_inv, hInv]
  obtain ⟨Y,f,hY,hForm⟩ :=
    real_form_of_center dim n m T l C hInt x hcenter.1 hx (fun y hy => (hcenter.2 y hy).symm)
  exact mem_signSubgroup_of_center dim l (CenterRankClassInternal.A dim n m T) g hg Y f hForm hY.symm

end Signs

section LiteralFirst

open HaltingLCSExtendInput HaltingLCSExtendWords.Base
variable {S₀ E G : Type} [Group G] [AddCommGroup E] [Module (ZMod 2) E] {r : ℕ} {hr : 4 < r}

/-- The distinguished last-column word with coefficient one is already
the literal degree-one root attached to the unit coefficient. -/
theorem spare_column_unit_literal (P : Input (manuscriptGeometry r hr) S₀ E G)
    (i : Fin r) :
    let _ := ParabolicFromExtension.orderedRoots P
    (spareColumn i (1 : BinaryAlgebra S₀) : G) =
      (P.X (Sum.inl i) spareLast (P.includeD (basisDigit (none : Option S₀)))).toMul := by
  let _ := ParabolicFromExtension.orderedRoots P
  have h := ParabolicFromExtension.root_first P (top_ne_spareLast i)
    (by change (0 : Fin 3) ≤ 2; decide : color (Sum.inl i : Index r) ≤ color spareLast)
    (basisDigit (none : Option S₀))
  rwa [first_unit] at h

end LiteralFirst
end
end HaltingLCS.ActualSelectedBlock
