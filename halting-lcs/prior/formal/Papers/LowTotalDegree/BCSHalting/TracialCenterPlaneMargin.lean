module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMarginEvent
import Mathlib.Tactic

/-! The angle-to-margin bridge for two actual bounded conditional
means. Half of their coefficient difference lies in the same center
box, so the canonical spectral margin event costs at most 400θ²ε. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterPlaneMargin

open Filter CenterSignRounding CenterCoefficientBall TracialMatrixQuotient
open TracialHilbertAction TracialDenseBounds TracialSignIndicators TracialCenterSpectralCovariance
open TracialCenterMarginEvent SignMajorityAngle

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type}

def halfDifference (f g : ∀ i, J i → ℝ) (i : ℕ) (j : J i) : ℝ :=
  (f i j - g i j) / 2

theorem halfDifference_bounded (f g : ∀ i, J i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1) (i : ℕ) (j : J i) :
    |halfDifference f g i j| ≤ 1 := by
  unfold halfDifference
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), div_le_iff₀ (by norm_num)]
  linarith only [(abs_sub _ _).trans (add_le_add (hf i j) (hg i j))]

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

theorem dense_half_difference (f g : ∀ i, J i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1) :
    dense dim Ω (ofCoefficients dim Z (halfDifference f g) (halfDifference_bounded f g hf hg)) =
      (1 / 2 : ℂ) •
        (dense dim Ω (ofCoefficients dim Z f hf) - dense dim Ω (ofCoefficients dim Z g hg)) := by
  have h :
      ofCoefficients dim Z (halfDifference f g) (halfDifference_bounded f g hf hg) =
        (1 / 2 : ℂ) • (ofCoefficients dim Z f hf - ofCoefficients dim Z g hg) := by
    apply Subtype.ext
    funext i
    change form (Z i) (halfDifference f g i) =
      (1 / 2 : ℂ) • (form (Z i) (f i) - form (Z i) (g i))
    have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hHalf, form_sub, ← form_smul]
    congr 1
    funext j
    unfold halfDifference
    ring
  rw [h]
  change denseLinear dim Ω ((1 / 2 : ℂ) • _) = _
  rw [map_smul, map_sub]
  rfl

theorem margin_event_mass_le (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖dense dim Ω (ofCoefficients dim Z f hf) - dense dim Ω (ofCoefficients dim Z g hg)‖ ≤
      2 * (1 / 10000 : ℝ) * Real.sqrt ε) :
    mass dim Ω (marginEvent dim Ω Z hΩ (halfDifference f g) (1 / 20)) ≤
      400 * (1 / 10000 : ℝ) ^ 2 * ε := by
  let a := ‖dense dim Ω (ofCoefficients dim Z f hf) - dense dim Ω (ofCoefficients dim Z g hg)‖
  have hc := margin_cost_tracial dim Ω Z hΩ (halfDifference f g)
    (halfDifference_bounded f g hf hg) (c := 1 / 20) (by norm_num)
  change (1 / 20 : ℝ) ^ 2 * _ ≤
    ‖dense dim Ω (ofCoefficients dim Z (halfDifference f g)
        (halfDifference_bounded f g hf hg))‖ ^ 2 at hc
  rw [dense_half_difference dim Ω Z f g hf hg, norm_smul,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by
      rw [norm_div, norm_one, Complex.norm_ofNat]] at hc
  exact chebyshev_cost (a := a) (norm_nonneg _) hε (by nlinarith only [hc]) h

end Papers.LowTotalDegree.BCSHalting.TracialCenterPlaneMargin
