module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
import Mathlib.Tactic

/-! The exact probability-space Chebyshev estimate for the line-to-plane
mean comparison, with the original 400 theta²ρ constant. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMarginMass

open MeasureTheory Filter Set ProbabilityBLRInvariantSigma ProbabilityBLRMaskedSigns
open ProbabilityBLRAngle HilbertSubgroupProjection
open scoped MeasureTheory InnerProductSpace symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)
variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

local notation "U" => koopman μ u hu

/-- The line-to-plane margin fails where the two actual means differ by
at least a tenth. -/
def margin (H P : Subgroup G) (D : Set X) : Set X :=
  {x | 1 / 10 ≤ |mean μ u P (signValue D) x - mean μ u H (signValue D) x|}

omit [IsProbabilityMeasure μ] in
theorem margin_measurable (H P : Subgroup G) (D : Set X) : MeasurableSet (margin μ u H P D) :=
  (continuous_abs.measurable.comp
    (((mean_measurable μ u P (signValue D)).mono (invariantSigma_le μ u P) le_rfl).sub
      ((mean_measurable μ u H (signValue D)).mono (invariantSigma_le μ u H) le_rfl)))
    measurableSet_Ici

/-- Chebyshev in the original probability space, with the actual conditional
means represented by the original fixed projections. -/
theorem margin_cost (P H : Subgroup G) {D : Set X} (hD : MeasurableSet D) :
    μ.real (margin μ u H P D) / 100 ≤
      ‖expectation U P (masked μ MeasurableSet.univ hD) -
        expectation U H (masked μ MeasurableSet.univ hD)‖ ^ 2 := by
  let a := expectation U P (masked μ MeasurableSet.univ hD)
  let b := expectation U H (masked μ MeasurableSet.univ hD)
  let B := margin μ u H P D
  have hB := margin_measurable μ u H P D
  have ha := masked_projection_ae μ u hu P (MeasurableSet.univ
    (m := invariantSigma μ u P)) hD
  have hb := masked_projection_ae μ u hu H (MeasurableSet.univ
    (m := invariantSigma μ u H)) hD
  rw [Set.indicator_univ] at ha hb
  change μ.real B / 100 ≤ ‖a-b‖^2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hI : ∫ x, B.indicator (fun _ => (1/100 : ℝ)) x ∂μ = μ.real B / 100 := by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
    ring
  rw [← hI]
  refine integral_mono_ae ((integrable_const (1 / 100 : ℝ)).indicator hB)
    (L2.integrable_inner (a-b) (a-b)) ?_
  filter_upwards [ha, hb, Lp.coeFn_sub a b] with x hax hbx hx
  change a x = _ at hax
  change b x = _ at hbx
  rw [hx, Pi.sub_apply, hax, hbx, Real.inner_apply]
  by_cases hxB : x ∈ B
  · have hh : 1 / 10 ≤ |mean μ u P (signValue D) x - mean μ u H (signValue D) x| := hxB
    rw [Set.indicator_of_mem hxB]
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 10) hh,
      sq_abs (mean μ u P (signValue D) x - mean μ u H (signValue D) x)]
  · rw [Set.indicator_of_notMem hxB]
    exact mul_self_nonneg _

/-- The line-to-plane angle applied after subtracting the true sign gives
the manuscript's 400 θ²ρ exceptional probability. -/
theorem margin_mass_from_angle (P Q H : Subgroup G)
    (hAngle : ‖(expectation U P).comp (expectation U Q) - expectation U H‖ ≤ 1 / 10000)
    {D A : Set X} (hD : MeasurableSet[invariantSigma μ u Q] D)
    (hA₁ : MeasurableSet[invariantSigma μ u P] A)
    (hA₂ : MeasurableSet[invariantSigma μ u Q] A)
    (hA₃ : MeasurableSet[invariantSigma μ u H] A) :
    μ.real (margin μ u H P D) ≤ 400 * (1 / 10000 : ℝ) ^ 2 * μ.real (D ∆ A) := by
  have hD' := invariantSigma_le μ u Q _ hD
  have hA' := invariantSigma_le μ u Q _ hA₂
  let x := masked μ MeasurableSet.univ hD'
  let y := masked μ MeasurableSet.univ hA'
  have hx : x ∈ fixed U Q := masked_fixed μ u hu Q MeasurableSet.univ hD
  have hyQ : y ∈ fixed U Q := masked_fixed μ u hu Q MeasurableSet.univ hA₂
  have hyP : y ∈ fixed U P := masked_fixed μ u hu P MeasurableSet.univ hA₁
  have hyH : y ∈ fixed U H := masked_fixed μ u hu H MeasurableSet.univ hA₃
  have h := SignCovarianceBounds.projection_difference_le
    (fixed U P) (fixed U Q) (fixed U H) hAngle ((fixed U Q).sub_mem hx hyQ)
  change ‖expectation U P (x-y) - expectation U H (x-y)‖ ≤ _ at h
  have e₁ : expectation U P y = y := (fixed U P).starProjection_eq_self_iff.mpr hyP
  have e₂ : expectation U H y = y := (fixed U H).starProjection_eq_self_iff.mpr hyH
  rw [map_sub, map_sub, e₁, e₂, sub_sub_sub_cancel_right] at h
  have hs := square_distance μ hD' hA'
  change ‖x-y‖^2 = _ at hs
  have hn : ‖x-y‖ = 2 * Real.sqrt (μ.real (D ∆ A)) := by
    have hc := Real.sq_sqrt (measureReal_nonneg (μ := μ) (s := D ∆ A))
    nlinarith only [hs, hc, norm_nonneg (x-y), Real.sqrt_nonneg (μ.real (D ∆ A))]
  rw [hn, ← mul_assoc, mul_comm (1 / 10000 : ℝ) 2] at h
  exact SignMajorityAngle.chebyshev_cost (norm_nonneg _)
    (measureReal_nonneg (μ := μ) (s := D ∆ A)) (margin_cost μ u hu P H hD') h

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMarginMass
