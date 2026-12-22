module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
import Mathlib.Tactic

/-! Generic weak-mean mass estimate: the two masked signs have a common
invariant conditional mean. The same exact scalar weak-mass inequality
as in §7 then applies to their actual intersection probabilities. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRWeakMass

open MeasureTheory Filter Set
open ProbabilityBLRInvariantSigma ProbabilityBLRMaskedSigns HilbertSubgroupProjection
open ProbabilityBLRAngle
open scoped InnerProductSpace symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)
variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

local notation "U" => koopman μ u hu

/-- Invariant event where the signed line mean has magnitude too small. -/
def weak (H : Subgroup G) (D : Set X) : Set X :=
  {x | |mean μ u H (signValue D) x| ≤ 9 / 10}

omit [IsProbabilityMeasure μ] in
theorem weak_measurable (H : Subgroup G) (D : Set X) :
    MeasurableSet[invariantSigma μ u H] (weak μ u H D) :=
  (continuous_abs.measurable.comp (mean_measurable μ u H (signValue D))) measurableSet_Iic

/-- The weak-set estimate with its exact constant, once the two pair
failures' intersections are bounded by their covariance estimates. -/
theorem weak_mass_from_intersections (P Q H : Subgroup G) (hPH : P ≤ H) (hQH : Q ≤ H)
    (hAngle : ‖(expectation U P).comp (expectation U Q) - expectation U H‖ ≤ 1 / 10000)
    {D E F₁ F₂ : Set X}
    (hD : MeasurableSet[invariantSigma μ u P] D)
    (hE : MeasurableSet[invariantSigma μ u Q] E)
    (hMean : mean μ u H (signValue D) =ᵐ[μ] mean μ u H (signValue E))
    (hCover : D ∆ E ≤ᵐ[μ] F₁ ∪ F₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (h₁ : μ.real (weak μ u H D ∩ F₁) ≤
      μ.real (weak μ u H D) * ε + (1 / 10000 : ℝ) * Real.sqrt (μ.real (weak μ u H D) * ε))
    (h₂ : μ.real (weak μ u H D ∩ F₂) ≤
      μ.real (weak μ u H D) * ε + (1 / 10000 : ℝ) * Real.sqrt (μ.real (weak μ u H D) * ε)) :
    μ.real (weak μ u H D) ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε := by
  let B := weak μ u H D
  have hB := weak_measurable μ u H D
  have hB' := invariantSigma_le μ u H _ hB
  have hD' := invariantSigma_le μ u P _ hD
  have hE' := invariantSigma_le μ u Q _ hE
  let x := masked μ hB' hD'
  let y := masked μ hB' hE'
  let m := expectation U H x
  have hx : x ∈ fixed U P := masked_fixed μ u hu P (invariantSigma_anti μ u hPH _ hB) hD
  have hy : y ∈ fixed U Q := masked_fixed μ u hu Q (invariantSigma_anti μ u hQH _ hB) hE
  have hmx : m =ᵐ[μ] B.indicator (mean μ u H (signValue D)) :=
    masked_projection_ae μ u hu H hB hD'
  have hmy' : expectation U H y =ᵐ[μ] B.indicator (mean μ u H (signValue E)) :=
    masked_projection_ae μ u hu H hB hE'
  have hmy : expectation U H y = m := by
    apply Lp.ext
    refine hmy'.trans (Filter.EventuallyEq.trans ?_ hmx.symm)
    filter_upwards [hMean] with z hz
    by_cases hzB : z ∈ B
    · rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzB, hz]
    · rw [Set.indicator_of_notMem hzB, Set.indicator_of_notMem hzB]
  have hm : ‖m‖ ^ 2 ≤ (81 / 100 : ℝ) * μ.real B :=
    masked_projection_sq_le μ u hu H hB hD' (fun _ hz => hz)
  have hUp := SignMajorityAngle.common_projection_correlation_le
    (fixed U P) (fixed U Q) (fixed U H) (fixed_anti U hPH) (fixed_anti U hQH)
    hAngle hx hy (masked_sq μ hB' hD') (masked_sq μ hB' hE') (rfl : expectation U H x = m) hmy hm
  change ⟪x, y⟫_ℝ ≤ _ at hUp
  have hInner : ⟪x, y⟫_ℝ = μ.real B - 2 * μ.real (B ∩ (D ∆ E)) :=
    masked_inner μ hB' hD' hE'
  rw [hInner] at hUp
  have hInc : (B ∩ (D ∆ E)) ≤ᵐ[μ] (B ∩ F₁) ∪ (B ∩ F₂) := by
    filter_upwards [hCover] with z hz hZ
    rcases hz hZ.2 with h | h
    · exact Or.inl ⟨hZ.1, h⟩
    · exact Or.inr ⟨hZ.1, h⟩
  have hBound := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hInc)
  change μ.real (B ∩ (D ∆ E)) ≤ μ.real ((B ∩ F₁) ∪ (B ∩ F₂)) at hBound
  have hSum := hBound.trans (measureReal_union_le (B ∩ F₁) (B ∩ F₂))
  apply SignCovarianceBounds.weak_mass_le (measureReal_nonneg (μ := μ) (s := B)) hε hεsmall
  change μ.real (B ∩ F₁) ≤ μ.real B * ε + _ at h₁
  change μ.real (B ∩ F₂) ≤ μ.real B * ε + _ at h₂
  linarith only [hUp, hSum, h₁, h₂]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRWeakMass
