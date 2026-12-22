module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterHammingMetric
public import Papers.LowTotalDegree.BCSHalting.SignCovarianceBounds
import Mathlib.Tactic

/-! The second angular estimate in §7: the conditional means on an
output plane and on the shared line are within 2θ√ε, computed in the
original tracial L² of actual center signs. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterPredictionAngle

open Filter CenterSignRounding TracialHilbertAction
open TracialCenterInvariantL2 TracialCenterHamming TracialCenterHammingMetric SignCovarianceBounds

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "sv" => signVector dim Ω Z

theorem prediction_angle
    (P Q D : Submodule ℂ (L2 dim Ω))
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    {θ : ℝ} (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ)
    (a b : Signs dim Ω Z) (ha : sv a ∈ Q) (hbQ : sv b ∈ Q) (hbP : sv b ∈ P) (hbD : sv b ∈ D) :
    ‖P.starProjection (sv a) - D.starProjection (sv a)‖ ≤
      2 * θ * Real.sqrt (hamming dim Ω Z a b) := by
  have hNorm : Real.sqrt (hamming dim Ω Z a b) = ‖sv a - sv b‖ / 2 := by
    rw [hamming_eq_sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    norm_num
  have h := projection_difference_le P Q D hAngle (Q.sub_mem ha hbQ)
  rw [map_sub, map_sub, P.starProjection_eq_self_iff.mpr hbP,
    D.starProjection_eq_self_iff.mpr hbD] at h
  have hid : P.starProjection (sv a) - sv b - (D.starProjection (sv a) - sv b) =
      P.starProjection (sv a) - D.starProjection (sv a) := by abel
  rw [hid] at h
  rw [hNorm]
  convert h using 1
  ring

end Papers.LowTotalDegree.BCSHalting.TracialCenterPredictionAngle
