import AuxiliaryExactH
import ParabolicFromExtension
import Mathlib.Algebra.CharP.Algebra

/-! The §7 root-coordinate identification, on the actual §5 coefficient
germs and original finite coordinate unitary maps. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace HaltingLCS.AuxiliaryGap.GermRootCoordinates

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (Index manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendTraceGerm.ApproxRoots (coeff coeff_unit coeff_generates)
open HaltingLCSExtendWords.Base (BinaryAlgebra)
open ALTTracialTransition (QuotUnits)
open ParabolicFromExtension (color)

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance binaryChar (S : Type) : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

variable {r : ℕ}

def HPair (i j : Index r) : Prop :=
  (color i = 1 ∧ color j = 1) ∨ (color i = 0 ∧ color j = 1) ∨
    (color i = 1 ∧ color j = 2) ∨ (color i = 0 ∧ color j = 2)

abbrev Pairs (r : ℕ) := {p : Index r × Index r // p.1 ≠ p.2 ∧ HPair p.1 p.2}

noncomputable instance (r : ℕ) : Fintype (Pairs r) := Fintype.ofFinite _

theorem pair_allowed (p : Pairs r) : color p.val.1 ≤ color p.val.2 := by
  rcases p.property.2 with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    simp [hi,hj]

variable {hr : 4 < r}
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ} {S : Type}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (↑Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (↑Ω : Filter ℕ) D A.unit)

def family (p : Pairs r) : RootFamily dim (V := D) :=
  fun n => (A.T n p.val.1 p.val.2).comp (A.includeD n).toAddMonoidHom

@[instance_reducible] def germOrderedRoots :
    Parabolic.OrderedRoots (Index r) (BinaryAlgebra S) (QuotUnits dim Ω) (@color r) :=
  ParabolicFromExtension.orderedRoots (A.extensionInput coords hunit)

def coefficientSpan : Submodule (ZMod 2) (BinaryAlgebra S) :=
  LinearMap.range (coeff coords)

include hunit in
theorem coefficientSpan_one : (1 : BinaryAlgebra S) ∈ coefficientSpan coords :=
  ⟨cls (↑Ω : Filter ℕ) D A.unit, coeff_unit A coords hunit⟩

theorem coefficientSpan_generates :
    Algebra.adjoin (ZMod 2) (coefficientSpan coords : Set (BinaryAlgebra S)) = ⊤ :=
  coeff_generates coords

theorem root_original_of_coeff (p : Pairs r) (a : ∀ i, D i) :
    let _ := germOrderedRoots A coords hunit
    (Parabolic.root p.val.1 p.val.2 p.property.1 (coeff coords (cls (↑Ω : Filter ℕ) D a)) :
      QuotUnits dim Ω) = originalRoot dim Ω (family A) p a := by
  let P := A.extensionInput coords hunit
  let _ := germOrderedRoots A coords hunit
  change ParabolicFromExtension.root P p.val.1 p.val.2 p.property.1
    (coeff coords (cls (↑Ω : Filter ℕ) D a)) = _
  rw [ParabolicFromExtension.root_eq_poly P p.property.1 (pair_allowed p)]
  change (A.extend coords hunit _ (coeff coords (cls (↑Ω : Filter ℕ) D a))).toMul = _
  rw [A.extend_coeff, mapGerm_cls, A.root_cls]
  rfl

theorem original_root_coordinates :
    let _ := germOrderedRoots A coords hunit
    RootCoordinateInput dim Ω (family A) (@color r)
      (MonoidHom.id (QuotUnits dim Ω)) (coefficientSpan coords) := by
  let P := A.extensionInput coords hunit
  let _ := germOrderedRoots A coords hunit
  refine ⟨⟨ParabolicFromExtension.middleHom P, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij a
    exact ParabolicFromExtension.middleHom_gen P hij a
  · intro p a
    let b := coeff coords (cls (↑Ω : Filter ℕ) D a)
    let g : QuotUnits dim Ω := Parabolic.root p.val.1 p.val.2 p.property.1 b
    refine ⟨g, ?_, root_original_of_coeff A coords hunit p a⟩
    have hj : color (Sum.inr (Sum.inl (0 : Fin 6)) : Index r) = 1 := rfl
    rw [HGroup, Parabolic.triangular_eq_all_three (@color r) _ hj]
    rcases p.property.2 with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact Subgroup.mem_sup_left (Parabolic.root_mem_block (@color r) p.property.1 hi hj b)
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Parabolic.root_mem_block (@color r) p.property.1 hi hj b)))
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Parabolic.root_mem_block (@color r) p.property.1 hi hj b)))
    · exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Parabolic.root_mem_block (@color r) p.property.1 hi hj b))
  · intro i j hij hi hj b hb
    obtain ⟨d,rfl⟩ := hb
    obtain ⟨a,rfl⟩ := cls_surjective (↑Ω : Filter ℕ) D d
    let p : Pairs r := ⟨(i,j),hij,Or.inl ⟨hi,hj⟩⟩
    exact ⟨p,a,root_original_of_coeff A coords hunit p a⟩
  · intro i j hij hi hj
    let p : Pairs r := ⟨(i,j),hij,Or.inr (Or.inl ⟨hi,hj⟩)⟩
    refine ⟨p,A.unit,?_⟩
    rw [← coeff_unit A coords hunit]
    exact root_original_of_coeff A coords hunit p A.unit
  · intro i j hij hi hj
    let p : Pairs r := ⟨(i,j),hij,Or.inr (Or.inr (Or.inl ⟨hi,hj⟩))⟩
    refine ⟨p,A.unit,?_⟩
    rw [← coeff_unit A coords hunit]
    exact root_original_of_coeff A coords hunit p A.unit

include hunit in
/-- The §5 full-corner output gives the actual §7 spectral hypothesis,
with literal coordinate unitary tuple and no H-gap assumption. -/
theorem actual_germ_spectral_input :
    let need := fun i => Fintype.card (D i)
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ (Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection.fixedSubspace
        (Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing.isoFamily
          (dimensions dim need) Ω (reconstructionTuple dim need (family A))))ᗮ,
        κ * ‖x‖ ^ 2 ≤ Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy.completedEnergy
          (dimensions dim need) Ω (reconstructionTuple dim need (family A)) x := by
  let _ := germOrderedRoots A coords hunit
  exact reconstructionTuple_spectral_input dim (fun i => Fintype.card (D i)) Ω (family A) (@color r)
    (MonoidHom.id (QuotUnits dim Ω)) (coefficientSpan coords)
    (by rw [ParabolicFromExtension.middle_card]; decide) (ParabolicFromExtension.last_card r)
    (coefficientSpan_one A coords hunit) (coefficientSpan_generates coords)
    (original_root_coordinates A coords hunit) (fun _ => le_rfl)

include hunit in
theorem actual_germ_commutant_iff_tuple :
    let need := fun i => Fintype.card (D i)
    let _ := germOrderedRoots A coords hunit
    ∀ x : TracialMatrixQuotient.RingQuotient (dimensions dim need) Ω,
      actualJointCommutant (B := BinaryAlgebra S) dim need Ω (@color r)
        (MonoidHom.id (QuotUnits dim Ω)) x ↔
      ∀ j : Seed ⊕ Pairs r, Commute
        (TracialMatrixQuotient.q (dimensions dim need) Ω
          (TracialMatrixQuotient.unitaryMatrix (dimensions dim need)
            (reconstructionTuple dim need (family A) j))) x := by
  let _ := germOrderedRoots A coords hunit
  exact actualJointCommutant_iff_tuple dim (fun i => Fintype.card (D i)) Ω (family A) (@color r)
    (MonoidHom.id (QuotUnits dim Ω)) (coefficientSpan coords)
    (by rw [ParabolicFromExtension.middle_card]; decide) (ParabolicFromExtension.last_card r)
    (coefficientSpan_one A coords hunit) (coefficientSpan_generates coords)
    (original_root_coordinates A coords hunit) (fun _ => le_rfl)

theorem actual_germ_spectral_input_from_nonzero
    (h : ∀ᶠ n in (↑Ω : Filter ℕ), A.unit n ≠ 0) :
    let need := fun i => Fintype.card (D i)
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ (Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection.fixedSubspace
        (Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing.isoFamily
          (dimensions dim need) Ω (reconstructionTuple dim need (family A))))ᗮ,
        κ * ‖x‖ ^ 2 ≤ Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy.completedEnergy
          (dimensions dim need) Ω (reconstructionTuple dim need (family A)) x := by
  obtain ⟨S,coords,hunit⟩ := A.exists_extension_coordinates h
  exact actual_germ_spectral_input A coords hunit

end

end HaltingLCS.AuxiliaryGap.GermRootCoordinates
