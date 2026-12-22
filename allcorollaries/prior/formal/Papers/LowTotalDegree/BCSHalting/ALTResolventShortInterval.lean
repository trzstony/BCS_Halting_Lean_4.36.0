module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventDifferentialBound
public import Papers.LowTotalDegree.BCSHalting.ALTResolventMultiplier
public import Papers.LowTotalDegree.BCSHalting.ALTResolventIntegration
public import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
import Mathlib.Tactic

/-! Control of the initial resolvent slice by its short affine interval,
on the genuine Frobenius matrix space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventShortInterval

open Matrix ALTPositiveResolventSteps ALTResolventDifferentialBound ALTResolventMultiplier
open ALTProjectionThreshold EffectiveConjugationError
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator

theorem path_multiplier (lam : ℝ) (hL : 0 < lam) (S F : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (t : ℝ) (ht : 0 ≤ t) (Y : Mat) :
    ‖ALTResolventDerivative.resolvent lam S F t * Y‖ ≤ lam⁻¹ * ‖Y‖ ∧
      ‖Y * ALTResolventDerivative.resolvent lam S F t‖ ≤ lam⁻¹ * ‖Y‖ := by
  rw [resolvent_path_eq]
  have hSf := hS.add (hF.smul ht)
  have hr := resolvent_nonneg lam hL _ hSf
  have hBound := resolvent_antitone lam hL 0 (S + t • F) Matrix.PosSemidef.zero hSf hSf.nonneg
  rw [resolvent_zero lam hL] at hBound
  exact multiplier_of_positive_order _ _ (inv_nonneg.mpr hL.le)
    (Matrix.nonneg_iff_posSemidef.mp hr) hBound Y

theorem initial_slice_bound (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) (t : ℝ) (ht : 0 ≤ t) :
    zNorm lam S F u 0 ≤ (1 + t / lam) * zNorm lam S F u t +
      (t / lam) * zNorm lam S F u 0 + (t / lam ^ 2) * errorNorm u F := by
  let D₀ := ALTResolventDerivative.resolvent lam S F 0
  let D := ALTResolventDerivative.resolvent lam S F t
  let A := ALTResolventDerivative.affine lam S F 0
  let B := ALTResolventDerivative.affine lam S F t
  let C₀ := comm u D₀ * F
  let C := comm u D * F
  let e := comm u F
  have hDA : D₀ * A = 1 := Ring.inverse_mul_cancel _
    (ALTResolventDerivative.affine_posDef lam hL S F hS hF 0 le_rfl).isUnit
  have hBD : B * D = 1 := Ring.mul_inverse_cancel _
    (ALTResolventDerivative.affine_posDef lam hL S F hS hF t ht).isUnit
  have hBA : B - A = t • F := by
    dsimp only [A, B, ALTResolventDerivative.affine]
    rw [zero_smul, add_zero, add_sub_cancel_left]
  have hEq : C₀ = C + t • (C₀ * D * F) + t • (D₀ * e * D * F) + t • (D₀ * F * C) := by
    have h := ALTResolventAlgebra.commutator_resolvent A B D₀ D u F t hBA hDA hBD
    simpa only [C₀, C, e, Matrix.mul_assoc] using h
  obtain ⟨hF'₁, hF'₂⟩ := complement_projection F hF.isHermitian.eq hF₂
  have hFc := projection_pos _ hF'₁ hF'₂
  have hFr (Y : Mat) : ‖Y * F‖ ≤ ‖Y‖ := by
    apply right_contraction
    simpa only [hF.isHermitian.eq, hF₂] using hFc
  have hFl (Y : Mat) : ‖F * Y‖ ≤ ‖Y‖ := by
    apply left_contraction
    simpa only [hF.isHermitian.eq, hF₂] using hFc
  have h0 (Y : Mat) : ‖D₀ * Y‖ ≤ lam⁻¹ * ‖Y‖ :=
    (path_multiplier lam hL S F hS hF 0 le_rfl Y).1
  have hD (Y : Mat) : ‖Y * D‖ ≤ lam⁻¹ * ‖Y‖ :=
    (path_multiplier lam hL S F hS hF t ht Y).2
  have h1 : ‖C₀ * D * F‖ ≤ lam⁻¹ * ‖C₀‖ := (hFr _).trans (hD C₀)
  have h2 : ‖D₀ * e * D * F‖ ≤ (lam⁻¹) ^ 2 * ‖e‖ := by
    calc
      _ ≤ ‖D₀ * e * D‖ := hFr _
      _ ≤ lam⁻¹ * ‖D₀ * e‖ := hD _
      _ ≤ lam⁻¹ * (lam⁻¹ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (h0 _) (inv_nonneg.mpr hL.le)
      _ = _ := by ring
  have h3 : ‖D₀ * F * C‖ ≤ lam⁻¹ * ‖C‖ := by
    rw [Matrix.mul_assoc]
    exact (h0 _).trans (mul_le_mul_of_nonneg_left (hFl _) (inv_nonneg.mpr hL.le))
  have hNorm : ‖C₀‖ ≤ ‖C‖ + t * (lam⁻¹ * ‖C₀‖) + t * ((lam⁻¹) ^ 2 * ‖e‖) +
      t * (lam⁻¹ * ‖C‖) := by
    calc
      ‖C₀‖ = ‖C + t • (C₀ * D * F) + t • (D₀ * e * D * F) + t • (D₀ * F * C)‖ :=
        congrArg (fun X : Mat => ‖X‖) hEq
      _ ≤ ‖C + t • (C₀ * D * F) + t • (D₀ * e * D * F)‖ + ‖t • (D₀ * F * C)‖ :=
        norm_add_le _ _
      _ ≤ (‖C + t • (C₀ * D * F)‖ + ‖t • (D₀ * e * D * F)‖) + ‖t • (D₀ * F * C)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖C‖ + ‖t • (C₀ * D * F)‖ + ‖t • (D₀ * e * D * F)‖) + ‖t • (D₀ * F * C)‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 ht))
          (mul_le_mul_of_nonneg_left h2 ht)) (mul_le_mul_of_nonneg_left h3 ht)
  change ‖C₀‖ ≤ (1 + t / lam) * ‖C‖ + (t / lam) * ‖C₀‖ + (t / lam ^ 2) * ‖e‖
  convert hNorm using 1
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem initial_slice_short_interval (lam : ℝ) (hL : 0 < lam) (S F u : Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ lam / 2) :
    zNorm lam S F u 0 ≤ 3 * zNorm lam S F u t + lam⁻¹ * errorNorm u F :=
  ALTResolventIntegration.early_comparison lam t _ _ _ hL ht ht' (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (initial_slice_bound lam hL S F u hS hF hF₂ t ht)

end Papers.LowTotalDegree.BCSHalting.ALTResolventShortInterval
