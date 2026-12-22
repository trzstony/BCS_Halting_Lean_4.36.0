module

public import Papers.LowTotalDegree.BCSHalting.BinaryAdaptedCoordinates
public import Papers.LowTotalDegree.BCSHalting.ElementaryParabolicNormalizer
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! The pointwise elementary subgroup attached to a binary span is
independent of both choices: a coordinate reference of the correct
dimension, and an invertible binary matrix transporting it to the span. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinarySpanTransport

open Matrix BinaryAdaptedCoordinates CorrectedCodeMatrixAction ElementaryBlockColumns
open ElementaryPermutationRoots ElementaryBlockPermutations ElementaryParabolicNormalizer
open BinaryLinearElementary
open scoped MatrixGroups

variable {I : Type}

def coordinateRestriction (S : Set I) :
    coordinateSpan S ≃ₗ[ZMod 2] (S → ZMod 2) := by
  classical
  let restrict : coordinateSpan S →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun x i := x.val i.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply LinearEquiv.ofBijective restrict
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun he ⟨i, hi⟩
    · exact (x.property i hi).trans (y.property i hi).symm
  · intro f
    let v (i : I) := if h : i ∈ S then f ⟨i, h⟩ else 0
    have hv : v ∈ coordinateSpan S := fun i hi => by simp [v, hi]
    refine ⟨⟨v, hv⟩, ?_⟩
    funext i
    change v i.val = f i
    simp [v, i.property]

theorem coordinateSpan_finrank (S : Set I) [Fintype S] :
    Module.finrank (ZMod 2) (coordinateSpan S) = Fintype.card S := by
  rw [(coordinateRestriction S).finrank_eq, Module.finrank_fintype_fun_eq_card]

variable [Fintype I] [DecidableEq I]

def linearOfUnit (M : (Matrix I I (ZMod 2))ˣ) : Columns (I := I) ≃ₗ[ZMod 2] Columns (I := I) :=
  (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv

theorem linearOfUnit_apply (M : (Matrix I I (ZMod 2))ˣ) (v : Columns (I := I)) :
    linearOfUnit M v = M.val *ᵥ v :=
  congrFun (congrArg DFunLike.coe (Matrix.GeneralLinearGroup.coe_toLin M)) v

theorem linearOfUnit_mul (M N : (Matrix I I (ZMod 2))ˣ) (v : Columns (I := I)) :
    linearOfUnit (M * N) v = linearOfUnit M (linearOfUnit N v) := by
  unfold linearOfUnit
  rw [map_mul]
  rfl

theorem linearOfUnit_one (v : Columns (I := I)) :
    linearOfUnit (1 : (Matrix I I (ZMod 2))ˣ) v = v := by
  rw [linearOfUnit_apply, Units.val_one, one_mulVec]

theorem linearOfUnit_inv_apply (M : (Matrix I I (ZMod 2))ˣ) (v : Columns (I := I)) :
    linearOfUnit M⁻¹ (linearOfUnit M v) = v := by
  rw [← linearOfUnit_mul, inv_mul_cancel, linearOfUnit_one]

theorem linearOfUnit_adaptedUnit {U W : Submodule (ZMod 2) (Columns (I := I))}
    (b : JointCoordinateBasis.JointBasis U W) : linearOfUnit (adaptedUnit b) = adaptedEquiv b := by
  ext v
  rw [linearOfUnit_apply, adaptedUnit_apply]

theorem equal_coordinate_cards {D E : Set I} [Fintype D] [Fintype E]
    (M N : (Matrix I I (ZMod 2))ˣ)
    (h : (coordinateSpan D).map (linearOfUnit M).toLinearMap =
        (coordinateSpan E).map (linearOfUnit N).toLinearMap) :
    Fintype.card D = Fintype.card E := by
  rw [← coordinateSpan_finrank D, ← coordinateSpan_finrank E]
  calc
    _ = Module.finrank (ZMod 2) ↥((coordinateSpan D).map (linearOfUnit M).toLinearMap) :=
      ((linearOfUnit M).finrank_map_eq (coordinateSpan D)).symm
    _ = Module.finrank (ZMod 2) ↥((coordinateSpan E).map (linearOfUnit N).toLinearMap) := by rw [h]
    _ = _ := (linearOfUnit N).finrank_map_eq (coordinateSpan E)

omit [Fintype I] [DecidableEq I] in
theorem perm_image_set_of_card {D E : Set I} [Fintype D] [Fintype E]
    (h : Fintype.card D = Fintype.card E) : ∃ σ : Equiv.Perm I, σ '' D = E := by
  let e := Fintype.equivOfCardEq h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : D => i.val) (fun i => (e i).val) Subtype.val_injective
    (Subtype.val_injective.comp e.injective)
  refine ⟨σ, ?_⟩
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [show σ j = (e ⟨j, hj⟩).val from hσ ⟨j, hj⟩]
    exact (e ⟨j, hj⟩).property
  · intro hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    exact ⟨j.val, j.property, (hσ j).trans (congrArg Subtype.val hj)⟩

theorem linearOfUnit_perm (σ : Equiv.Perm I) (v : Columns (I := I)) :
    linearOfUnit (permUnits σ) v = v ∘ σ.symm := by
  rw [linearOfUnit_apply, permUnits_val, permMatrix_mulVec]
  rfl

theorem perm_map_coordinateSpan (σ : Equiv.Perm I) (D : Set I) :
    (coordinateSpan D).map (linearOfUnit (permUnits σ)).toLinearMap =
      coordinateSpan (σ '' D) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩ i hi
    change linearOfUnit (permUnits σ) v i = 0
    rw [linearOfUnit_perm]
    exact hv _ (fun h => hi ⟨σ.symm i, h, σ.apply_symm_apply i⟩)
  · intro hx
    let v : Columns (I := I) := x ∘ σ
    refine ⟨v, ?_, ?_⟩
    · intro j hj
      exact hx _ (fun ⟨i, hi, he⟩ => hj (σ.injective he ▸ hi))
    · change linearOfUnit (permUnits σ) v = x
      rw [linearOfUnit_perm]
      funext i
      simp [v]

variable {A : Type} [Ring A] [CharP A 2]

theorem binaryGL_perm (σ : Equiv.Perm I) :
    binaryGL (A := A) (permUnits σ) = permutation σ := by
  apply Subtype.ext
  apply Units.ext
  change (scalarEmbedding (A := A)).mapMatrix ((σ⁻¹).permMatrix (ZMod 2)) =
    (σ⁻¹).permMatrix A
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]
  split <;> simp_all

private theorem subgroup_map_conj_mul {G : Type*} [Group G] (P : Subgroup G) (g h : G) :
    P.map (MulAut.conj (g * h)).toMonoidHom =
      (P.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  change (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
  group

/-- The actual group (P_U) does not depend on which coordinate set
and binary change of basis are used to represent the subspace (U). -/
theorem transported_outside_independent (D E : Set I) (M N : (Matrix I I (ZMod 2))ˣ)
    (h : (coordinateSpan D).map (linearOfUnit M).toLinearMap =
        (coordinateSpan E).map (linearOfUnit N).toLinearMap) :
    (outside (A := A) D).map (MulAut.conj (binaryGL M)).toMonoidHom =
      (outside (A := A) E).map (MulAut.conj (binaryGL N)).toMonoidHom := by
  classical
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite E
  obtain ⟨σ, hσ⟩ := perm_image_set_of_card (equal_coordinate_cards M N h)
  let S : (Matrix I I (ZMod 2))ˣ := permUnits σ
  have hS : (coordinateSpan D).map (linearOfUnit S).toLinearMap = coordinateSpan E := by
    rw [show S = permUnits σ from rfl, perm_map_coordinateSpan, hσ]
  have hTrans : ∀ v : Columns (I := I), (∀ i ∉ D, v i = 0) →
      ∀ i ∉ D, (((N * S)⁻¹ * M).val *ᵥ v) i = 0 := by
    intro v hv
    have ha : linearOfUnit M v ∈ (coordinateSpan E).map (linearOfUnit N).toLinearMap :=
      h ▸ (show linearOfUnit M v ∈ _ from ⟨v, hv, rfl⟩)
    obtain ⟨w, hw, he⟩ := ha
    have hw' : w ∈ (coordinateSpan D).map (linearOfUnit S).toLinearMap := hS ▸ hw
    obtain ⟨z, hz, hz'⟩ := hw'
    have hEq : linearOfUnit (N * S) z = linearOfUnit M v := by
      rw [linearOfUnit_mul]
      change linearOfUnit S z = w at hz'
      change linearOfUnit N w = linearOfUnit M v at he
      rw [hz', he]
    have hEq' : linearOfUnit ((N * S)⁻¹ * M) v = z := by
      rw [linearOfUnit_mul, ← hEq, linearOfUnit_inv_apply]
    rw [← linearOfUnit_apply, hEq']
    exact hz
  have h0 := transported_outside_eq (A := A) D M (N * S) hTrans
  rw [map_mul, subgroup_map_conj_mul, show binaryGL (A := A) S = permutation σ from binaryGL_perm σ,
    outside_map_permutation, hσ] at h0
  exact h0

end Papers.LowTotalDegree.BCSHalting.BinarySpanTransport
