module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
import Mathlib.Tactic

/-! The end of the weighted nonhalting contradiction. The prior
dimension-free marker survival estimate needs no individual relator bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedMarker

open Matrix SlofstraSixRows BaseRestrictionGap
open scoped Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

/-- A small mean defect plus the two special-system errors contradicts the
separation premise. No minimum relator weight appears. -/
theorem contradict_small_combined_error (w a j t : U n) (δ meanError : ℝ)
    (hδ : 0 < δ) (hm : 0 ≤ meanError)
    (hMean : 1 / 2 ≤ hsDistance w 1 → δ ≤ meanError)
    (hSum : meanError + hsDistance j (w * a * w⁻¹ * a⁻¹) ^ 2 +
      hsDistance (t * j * t⁻¹) (-j) ^ 2 ≤ min (δ / 2) (1 / 16)) : False := by
  have hSmall := hSum.trans (min_le_right _ _)
  have hcomm : hsDistance j (w * a * w⁻¹ * a⁻¹) ≤ 1 / 4 := by
    apply le_of_not_gt
    intro h
    have hsq := mul_pos (sub_pos.mpr h)
      (show 0 < hsDistance j (w * a * w⁻¹ * a⁻¹) + 1 / 4 by linarith only [h])
    nlinarith only [hSmall, hm, hsq, sq_nonneg (hsDistance (t * j * t⁻¹) (-j))]
  have hflip : hsDistance (t * j * t⁻¹) (-j) ≤ 1 / 4 := by
    apply le_of_not_gt
    intro h
    have hsq := mul_pos (sub_pos.mpr h)
      (show 0 < hsDistance (t * j * t⁻¹) (-j) + 1 / 4 by linarith only [h])
    nlinarith only [hSmall, hm, hsq, sq_nonneg (hsDistance j (w * a * w⁻¹ * a⁻¹))]
  have hLower := hMean (word_survives_of_marker w a j t hcomm hflip).le
  have hu := hSum.trans (min_le_left _ _)
  nlinarith only [hu, hLower, hδ, sq_nonneg (hsDistance j (w * a * w⁻¹ * a⁻¹)),
    sq_nonneg (hsDistance (t * j * t⁻¹) (-j))]

/-- A uniform upper bound of the form C√η yields a forbidden interval
of scores, with the very same gap used in the revised weighted proof. -/
theorem forbidden_rejection (w a j t : U n) (δ meanError C η : ℝ)
    (hδ : 0 < δ) (hC : 0 < C) (hm : 0 ≤ meanError)
    (hMean : 1 / 2 ≤ hsDistance w 1 → δ ≤ meanError)
    (hSum : meanError + hsDistance j (w * a * w⁻¹ * a⁻¹) ^ 2 +
      hsDistance (t * j * t⁻¹) (-j) ^ 2 ≤ C * Real.sqrt η) :
    (min (δ / 2) (1 / 16) / C) ^ 2 < η := by
  by_contra! h
  have he : 0 ≤ min (δ / 2) (1 / 16) / C := by positivity
  have hs := (Real.sqrt_le_iff).2 ⟨he, h⟩
  apply contradict_small_combined_error w a j t δ meanError hδ hm hMean
  apply hSum.trans
  simpa only [mul_comm C] using (le_div_iff₀ hC).mp hs

end Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedMarker
