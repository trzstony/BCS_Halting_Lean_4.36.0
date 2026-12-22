module

public import Papers.LowTotalDegree.BCSHalting.CenterRankClassSignLift
public import Papers.LowTotalDegree.BCSHalting.LocalCenterNormalizer
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
import Mathlib.Tactic

/-! Any action normalizing the rank-class internal commutant
preserves the actual coordinate sign subgroup. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterRankClassNormalizer
open Filter Matrix TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open TracialCenterSpectralCovariance TracialCenterSignModule CenterRankClassInternal
open CenterRankClassSignLift LocalCenterNormalizer
open scoped BigOperators

variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (dim : ℕ → ℕ) (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (n i j)]
variable (T : ∀ i : ℕ, Matrix (Σ j : J i, Fin (n i j) × Fin (r i j))
  (Σ j : J i, Fin (n i j) × Fin (r i j)) ℂ ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
variable (l : Filter ℕ) (C : Subring (RingQuotient dim l))

omit [∀ i j, NeZero (n i j)] in
theorem sign_in_center (hC : HasInternalRankModel dim n r T l C)
    (x : TracialUnitaryQuotient.GroupQuotient l dim)
    (hx : x ∈ signSubgroup dim l (A dim n r T)) :
    (embedUnits dim l x).val ∈ centerIn C := by
  obtain ⟨bits, rfl⟩ := hx
  let f (i : ℕ) (j : J i) := phase (bits.toAdd i j)
  have hf (i : ℕ) (j : J i) : |f i j| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    change Real.sqrt (phase (bits.toAdd i j) ^ 2) ≤ 1
    rw [phase_sq, Real.sqrt_one]
  have hseq : ofCoefficients dim (A dim n r T) f hf =
      unitaryMatrix dim (bitUnits dim (A dim n r T) bits.toAdd) := by
    apply Subtype.ext
    funext i
    rfl
  change (embedUnits dim l
    (TracialUnitaryQuotient.q l dim (bitUnits dim (A dim n r T) bits.toAdd))).val
    ∈ centerIn C
  rw [embedUnits_mk]
  change q dim l (unitaryMatrix dim (bitUnits dim (A dim n r T) bits.toAdd)) ∈ centerIn C
  rw [← hseq]
  obtain ⟨hmem, hc⟩ := form_central dim n r T l C hC f hf
  refine ⟨hmem, fun y hy => ?_⟩
  exact (congrArg Subtype.val (Subring.mem_center_iff.mp hc ⟨y, hy⟩)).symm

variable {G : Type} [Group G]
variable (φ : G →* TracialUnitaryQuotient.GroupQuotient l dim)

set_option synthInstance.maxHeartbeats 240000 in
-- The internal commutant lives in a dependent matrix quotient.
theorem preserves_signs (hC : HasInternalRankModel dim n r T l C)
    (hN : ∀ g x, x ∈ C → exactAction dim l φ g x ∈ C) :
    ∀ g x, x ∈ signSubgroup dim l (A dim n r T) →
      φ g * x * (φ g)⁻¹ ∈ signSubgroup dim l (A dim n r T) := by
  apply preserves_signs_of_center dim l (A dim n r T) φ
  intro g x hx
  let z := (embedUnits dim l x).val
  let z' := (embedUnits dim l (φ g * x * (φ g)⁻¹)).val
  have h₀ : z ∈ centerIn C := sign_in_center dim n r T l C hC x hx
  have h₁ : z' = exactAction dim l φ g z := by
    rw [exactAction_apply]
    simp only [z, z', map_mul, map_inv, Units.val_mul]
    rfl
  have hinv (y : RingQuotient dim l) (hy : y ∈ C) :
      (exactAction dim l φ g).symm y ∈ C := by
    have he := hN g⁻¹ y hy
    have hf : exactAction dim l φ g⁻¹ = (exactAction dim l φ g)⁻¹ :=
      (exactAction dim l φ).map_inv g
    change ((exactAction dim l φ g)⁻¹) y ∈ C
    rw [← hf]
    exact he
  have h₂ : z' ∈ centerIn C := by
    rw [h₁]
    exact maps_center C (exactAction dim l φ g) (hN g) hinv h₀
  have hs : (φ g * x * (φ g)⁻¹) * (φ g * x * (φ g)⁻¹) = 1 := by
    calc
      _ = φ g * (x * x) * (φ g)⁻¹ := by group
      _ = 1 := by rw [sign_square dim l (A dim n r T) hx, mul_one, mul_inv_cancel]
  let u := embedUnits dim l (φ g * x * (φ g)⁻¹)
  have hu : u * u = 1 := by rw [← map_mul, hs, map_one]
  have hi : u⁻¹ = u := (eq_inv_of_mul_eq_one_right hu).symm
  have hStar : star z' = z' := by
    rw [show z' = u.val from rfl, embedUnits_star dim l (φ g * x * (φ g)⁻¹)]
    exact congrArg Units.val hi
  obtain ⟨Y, f, hY, hf⟩ := real_form_of_center dim n r T l C hC z' h₂.1 hStar
    (fun y hy => (h₂.2 y hy).symm)
  exact ⟨Y, f, hf, hY.symm⟩

end Papers.LowTotalDegree.BCSHalting.CenterRankClassNormalizer
