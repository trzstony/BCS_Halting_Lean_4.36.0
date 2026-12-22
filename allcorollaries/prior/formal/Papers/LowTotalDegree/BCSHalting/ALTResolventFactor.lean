module

public import Papers.LowTotalDegree.BCSHalting.ALTInverseRoot
public import Papers.LowTotalDegree.BCSHalting.ALTPositiveResolventSteps
public import Papers.LowTotalDegree.BCSHalting.ALTResolventMultiplier
public import Papers.LowTotalDegree.BCSHalting.ALTResolventDoubledSymmetry
public import Papers.LowTotalDegree.BCSHalting.ALTContractionLift
import Mathlib.Tactic

/-! The square-root Woodbury factor in ALT Lemma 3.3, with its actual
matrix product-rule estimate in the Frobenius norm. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventFactor

open Matrix ALTPositiveResolventSteps ALTResolventMultiplier ALTInverseRoot ALTProjectionThreshold
open ALTContractionLift ALTSignedMatrixFamily EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator
local notation "rslv" => ALTPositiveResolventSteps.resolvent

def pivot (lam : ℝ) (S F : Mat) : Mat := 1 + F * rslv lam S * F

def factor (lam : ℝ) (S F : Mat) : Mat := √lam • (rslv lam S * F * inverseRoot (pivot lam S F))

theorem pivot_ge_one (lam : ℝ) (hL : 0 < lam) (S F : Mat)
    (hS : S.PosSemidef) (hF : Fᴴ = F) : 1 ≤ pivot lam S F := by
  have hR := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)
  have h := hR.conjTranspose_mul_mul_same F
  rw [hF] at h
  exact le_add_of_nonneg_right h.nonneg

theorem pivot_posDef (lam : ℝ) (hL : 0 < lam) (S F : Mat)
    (hS : S.PosSemidef) (hF : Fᴴ = F) : (pivot lam S F).PosDef := by
  have hR := Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)
  have h := hR.conjTranspose_mul_mul_same F
  rw [hF] at h
  exact Matrix.PosDef.one.add_posSemidef h

theorem factor_gram (lam : ℝ) (hL : 0 < lam) (S F : Mat) (hS : S.PosSemidef)
    (hF : F.PosSemidef) (hF₂ : F * F = F) : factor lam S F * (factor lam S F)ᴴ =
      increment lam S F := by
  let R := rslv lam S
  let H := pivot lam S F
  let C := inverseRoot H
  have hR := (Matrix.nonneg_iff_posSemidef.mp (resolvent_nonneg lam hL S hS)).isHermitian.eq
  have hC := (Matrix.nonneg_iff_posSemidef.mp (inverseRoot_nonneg H)).isHermitian.eq
  have hP := pivot_posDef lam hL S F hS hF.isHermitian.eq
  have hC₂ : C * C = Ring.inverse H :=
    inverseRoot_sq H hP.isHermitian (pivot_ge_one lam hL S F hS hF.isHermitian.eq) hP.isUnit
  change (√lam • (R * F * C)) * (√lam • (R * F * C))ᴴ = _
  rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_smul_comm, Real.mul_self_sqrt hL.le,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC, hF.isHermitian.eq, hR]
  have he : (R * F * C) * (C * (F * R)) = R * F * (C * C) * F * R := by noncomm_ring
  rw [he, hC₂, increment_woodbury lam hL S F hS hF hF₂]
  rfl

theorem resolvent_multiplier (lam : ℝ) (hL : 0 < lam) (S : Mat)
    (hS : S.PosSemidef) (A : Mat) :
    ‖rslv lam S * A‖ ≤ lam⁻¹ * ‖A‖ ∧ ‖A * rslv lam S‖ ≤ lam⁻¹ * ‖A‖ := by
  have hR := resolvent_nonneg lam hL S hS
  have hTop := resolvent_antitone lam hL 0 S Matrix.PosSemidef.zero hS hS.nonneg
  rw [resolvent_zero lam hL] at hTop
  exact multiplier_of_positive_order _ _ (inv_nonneg.mpr hL.le)
    (Matrix.nonneg_iff_posSemidef.mp hR) hTop A

theorem projection_multiplier (F : Mat) (hF : F.PosSemidef) (hF₂ : F * F = F) (A : Mat) :
    ‖F * A‖ ≤ ‖A‖ ∧ ‖A * F‖ ≤ ‖A‖ := by
  have hFc := complement_projection F hF.isHermitian.eq hF₂
  have he : (1 - F * Fᴴ).PosSemidef := by
    simpa only [hF.isHermitian.eq, hF₂] using projection_pos _ hFc.1 hFc.2
  have he' : (1 - Fᴴ * F).PosSemidef := by simpa only [hF.isHermitian.eq] using he
  exact ⟨left_contraction F A he', right_contraction F A he⟩

theorem pivot_comm_bound (lam : ℝ) (hL : 0 < lam) (S F w : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) :
    ‖comm w (pivot lam S F)‖ ≤ 2 * lam⁻¹ * ‖comm w F‖ +
      ‖comm w (rslv lam S) * F‖ := by
  let R := rslv lam S
  let e := comm w F
  let z := comm w R * F
  have hE : comm w (pivot lam S F) = e * R * F + F * z + F * R * e := by
    unfold pivot e z R
    have h0 : comm w 1 = 0 := by simp [ALTResolventAlgebra.commutator]
    rw [ALTResolventAlgebra.commutator_add, h0, zero_add, ALTResolventAlgebra.commutator_mul,
      ALTResolventAlgebra.commutator_mul, Matrix.add_mul, Matrix.mul_assoc F]
  rw [hE]
  have h1 : ‖e * R * F‖ ≤ lam⁻¹ * ‖e‖ :=
    ((projection_multiplier F hF hF₂ (e * R)).2).trans ((resolvent_multiplier lam hL S hS e).2)
  have h2 : ‖F * z‖ ≤ ‖z‖ := (projection_multiplier F hF hF₂ z).1
  have h3 : ‖F * R * e‖ ≤ lam⁻¹ * ‖e‖ := by
    rw [Matrix.mul_assoc]
    exact ((projection_multiplier F hF hF₂ (R * e)).1).trans
      ((resolvent_multiplier lam hL S hS e).1)
  have h4 := (norm_add_le (e * R * F + F * z) (F * R * e)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  change _ ≤ 2 * lam⁻¹ * ‖e‖ + ‖z‖
  linarith

theorem factor_comm_bound (lam : ℝ) (hL : 0 < lam) (S F : Mat) (w : unitary Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) :
    ‖comm (w : Mat) (factor lam S F)‖ ≤ √lam *
      ((1 + (1 / 2) * lam⁻¹) * ‖comm (w : Mat) (rslv lam S) * F‖ +
        (lam⁻¹ + (lam⁻¹) ^ 2) * ‖comm (w : Mat) F‖) := by
  let R := rslv lam S
  let H := pivot lam S F
  let C := inverseRoot H
  let e := comm (w : Mat) F
  let z := comm (w : Mat) R * F
  have hP := pivot_posDef lam hL S F hS hF.isHermitian.eq
  have hHp := pivot_ge_one lam hL S F hS hF.isHermitian.eq
  have hC : ∀ X : Mat, ‖X * C‖ ≤ ‖X‖ := fun X => by
    simpa only [one_mul] using (multiplier_of_positive_order C 1 zero_le_one
      (Matrix.nonneg_iff_posSemidef.mp (inverseRoot_nonneg H))
      (by simpa only [one_smul] using inverseRoot_le_one H hP.isHermitian hHp) X).2
  have hCe : ‖comm (w : Mat) C‖ ≤ lam⁻¹ * ‖e‖ + (1 / 2) * ‖z‖ := by
    have he := inverseRoot_comm_bound w H hP.isHermitian hHp
    have hf := pivot_comm_bound lam hL S F (w : Mat) hS hF hF₂
    change ‖comm (w : Mat) C‖ ≤ (1 / 2) * ‖comm (w : Mat) H‖ at he
    exact he.trans ((mul_le_mul_of_nonneg_left hf
      (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq (by ring))
  have hExp : comm (w : Mat) (factor lam S F) =
      √lam • (z * C + R * e * C + R * F * comm (w : Mat) C) := by
    unfold factor C H z R e
    rw [ALTResolventAlgebra.commutator_smul, ALTResolventAlgebra.commutator_mul,
      ALTResolventAlgebra.commutator_mul, Matrix.add_mul]
  rw [hExp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 := hC z
  have h2 := (hC (R * e)).trans ((resolvent_multiplier lam hL S hS e).1)
  have h3 : ‖R * F * comm (w : Mat) C‖ ≤ lam⁻¹ * (lam⁻¹ * ‖e‖ + (1 / 2) * ‖z‖) := by
    rw [Matrix.mul_assoc]
    apply ((resolvent_multiplier lam hL S hS _).1).trans
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
    exact ((projection_multiplier F hF hF₂ _).1).trans hCe
  have hAll := (norm_add_le (z * C + R * e * C) (R * F * comm (w : Mat) C)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  change _ ≤ (1 + (1 / 2) * lam⁻¹) * ‖z‖ + (lam⁻¹ + lam⁻¹ ^ 2) * ‖e‖
  exact hAll.trans_eq (by ring)

end Papers.LowTotalDegree.BCSHalting.ALTResolventFactor
