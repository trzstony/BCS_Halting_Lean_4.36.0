import GermFirstCenterGap
import CenterOrbitProjection
import ALTModelCenterAtoms

/-! The precise first-block action preserves the center of the actual
amplified tuple commutant. No coordinate invariance of the rank algebras
is asserted before taking the tracial quotient. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace HaltingLCS.AuxiliaryGap.GermCenterStability

open Filter
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits (Index manuscriptGeometry)
open HaltingLCSExtendGerm
open HaltingLCSExtendInput (Coordinates basisDigit)
open HaltingLCSExtendTraceGerm
open HaltingLCSExtendWords.Base (BinaryAlgebra)
open HaltingLCS.SpectralRoots.SteinbergPresentation (Steinberg)
open ALTTracialTransition (QuotUnits)
open TracialMatrixQuotient (BSeq RingQuotient)
open TracialDenseBounds
open TracialQuotientAction
open LocalCenterNormalizer
open ParabolicFromExtension (color)

noncomputable section

theorem commute_inner_iff {R : Type} [Ring R] (q u : Rˣ) (x : R) :
    Commute (u : R) (inner q x) ↔ Commute (((q⁻¹ * u * q : Rˣ)) : R) x := by
  have he : inner q (((q⁻¹ * u * q : Rˣ)) : R) = (u : R) := by
    change (q : R) * ↑(q⁻¹ * u * q) * (↑q⁻¹ : R) = _
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  constructor
  · intro h
    change (↑(q⁻¹ * u * q) : R) * x = x * ↑(q⁻¹ * u * q)
    apply (inner q).injective
    rw [map_mul, map_mul, he]
    exact h.eq
  · intro h
    have hm := h.map (inner q)
    rwa [he] at hm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance binaryChar (S : Type) : CharP (BinaryAlgebra S) 2 :=
  ((algebraMap (ZMod 2) (BinaryAlgebra S)).charP_iff_charP 2).mp inferInstance

variable {r : ℕ} {hr : 4 < r}
variable {D E : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, AddCommGroup (D n)]
variable [∀ n, Module (ZMod 2) (D n)] [∀ n, AddCommGroup (E n)] [∀ n, Module (ZMod 2) (E n)]
variable {dim : ℕ → ℕ} {Ω : Ultrafilter ℕ} {S : Type}
variable (A : ApproxRoots (↑Ω : Filter ℕ) dim D E (manuscriptGeometry r hr))
variable (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (↑Ω : Filter ℕ) D)
variable (hunit : coords (basisDigit none) = cls (↑Ω : Filter ℕ) D A.unit)

local notation "need" => GermFirstBlock.need (D := D)
local notation "d" => dimensions dim need
local notation "U" => reconstructionTuple dim need (GermRootCoordinates.family A)
local notation "Q" => RingQuotient d (↑Ω : Filter ℕ)
local notation "C" => ALTModelCenterAtoms.tupleCommutant d Ω U
local notation "qA" => quotientAmplification dim need Ω
local notation "emb" => embedUnits d (↑Ω : Filter ℕ)

include hunit in
theorem maps_actual_commutant (p : (GermFirstBlock.firstHom (A.extensionInput coords hunit)).range)
    (x : Q) (hx : x ∈ C) :
    inner (emb (qA p.val)) x ∈ C := by
  let P := A.extensionInput coords hunit
  let _ := ParabolicFromExtension.orderedRoots P
  let H := HGroup (B := BinaryAlgebra S) (G := QuotUnits dim Ω) (@color r)
  have hpNorm : p.val ∈ Subgroup.normalizer (H : Set (QuotUnits dim Ω)) :=
    GermFirstBlock.first_normalizes_H P p.property
  have hEq := GermRootCoordinates.actual_germ_commutant_iff_tuple A coords hunit
  have hx' := (hEq x).mpr ((ALTModelCenterAtoms.mem_tupleCommutant d Ω U x).mp hx)
  apply (ALTModelCenterAtoms.mem_tupleCommutant d Ω U _).mpr
  apply (hEq _).mp
  refine ⟨?_, ?_⟩
  · intro s
    let a := TracialUnitaryQuotient.q (↑Ω : Filter ℕ) d (auxiliaryTuple dim need s)
    let v := qA p.val
    change Commute (emb a).val (inner (emb v) x)
    rw [commute_inner_iff]
    have hA : Commute v a := quotientAmplification_commutes_auxiliary dim need Ω p.val s
    have he : v⁻¹ * a * v = a := by rw [mul_assoc, ← hA.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [← map_inv, ← map_mul, ← map_mul, he]
    exact hx'.1 s
  · intro g hg
    change g ∈ H at hg
    have hinv := (Subgroup.normalizer (H : Set (QuotUnits dim Ω))).inv_mem hpNorm
    have hh : p.val⁻¹ * g * p.val ∈ H := by
      have h := (Subgroup.mem_normalizer_iff.mp hinv g).mp hg
      simpa only [inv_inv] using h
    change Commute (emb (qA g)).val (inner (emb (qA p.val)) x)
    rw [commute_inner_iff, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
    exact hx'.2 _ hh

include hunit in
theorem firstAction_preserves_center (g : Steinberg (GermFirstBlock.First r) (BinaryAlgebra S))
    (x : Q) (hx : x ∈ centerIn C) :
    exactAction d Ω (GermFirstCenterGap.firstQuotientRep A coords hunit) g x ∈ centerIn C := by
  let p : (GermFirstBlock.firstHom (A.extensionInput coords hunit)).range :=
    ⟨GermFirstBlock.firstHom (A.extensionInput coords hunit) g, ⟨g,rfl⟩⟩
  let f := inner (emb (qA p.val))
  have hInv : f.symm = inner (emb (qA (p⁻¹).val)) := by
    change (inner (emb (qA p.val))).symm = _
    rw [Subgroup.coe_inv, map_inv, map_inv]
    exact (map_inv innerHom (emb (qA p.val))).symm
  change f x ∈ centerIn C
  exact maps_center C f (maps_actual_commutant A coords hunit p)
    (fun y hy => by rw [hInv]; exact maps_actual_commutant A coords hunit p⁻¹ y hy) hx

include hunit in
theorem firstProjection_in_center (hΩ : (Ω : Filter ℕ) ≤ atTop) (X : BSeq d)
    (hX : TracialMatrixQuotient.q d Ω X ∈ centerIn C) :
    ∃ Y : BSeq d,
      dense d Ω Y = GermFirstCenterGap.firstProjection A coords hunit (dense d Ω X) ∧
      TracialMatrixQuotient.q d Ω Y ∈ centerIn C :=
  CenterOrbitProjection.expectation_center d Ω hΩ
    (GermFirstCenterGap.firstQuotientRep A coords hunit)
    (Set.range (ALTModelCenterAtoms.tupleUnit d Ω U)) X
    (fun g => firstAction_preserves_center A coords hunit g _ hX)

end

end HaltingLCS.AuxiliaryGap.GermCenterStability
