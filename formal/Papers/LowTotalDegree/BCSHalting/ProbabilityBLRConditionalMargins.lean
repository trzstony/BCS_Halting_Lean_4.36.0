module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic

/-! From the signed line and plane margins to the literal conditional
failure bound of 1/10. The final measure argument is on measurable events. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalMargins

open MeasureTheory Filter Set ProbabilityBLRInvariantSigma
open ProbabilityBLRConditionalEvents ProbabilityBLRMaskedSigns
open scoped MeasureTheory symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)

/-- The good event in one row: the line mean is strong and the plane
mean differs from it by less than a tenth. -/
def good (H K : Subgroup G) (D : Set X) : Set X :=
  {x | 9 / 10 < |mean μ u H (signValue D) x| ∧
    |mean μ u K (signValue D) x - mean μ u H (signValue D) x| < 1 / 10}

omit [IsProbabilityMeasure μ] in
/-- Both threshold conditions are measurable on the plane invariants. -/
theorem good_measurable {H K : Subgroup G} (hKH : K ≤ H) (D : Set X) :
    MeasurableSet[invariantSigma μ u K] (good μ u H K D) := by
  have hH := (mean_measurable μ u H (signValue D)).mono
    (invariantSigma_anti μ u hKH) le_rfl
  have hK := mean_measurable μ u K (signValue D)
  exact ((continuous_abs.measurable.comp hH) measurableSet_Ioi).inter
    ((continuous_abs.measurable.comp (hK.sub hH)) measurableSet_Iio)

open scoped Classical in
/-- If the tested sign is measurable in the conditioning sigma-algebra,
conditional disagreement has the ordinary "p or 1-p" form. -/
theorem condProb_symmDiff_known (K : Subgroup G) {D R : Set X} (hD : MeasurableSet D)
    (hR : MeasurableSet[invariantSigma μ u K] R) :
    condProb μ u K (D ∆ R) =ᵐ[μ]
      fun x => if x ∈ R then 1 - condProb μ u K D x else condProb μ u K D x := by
  classical
  have he : ind (D ∆ R) = R.indicator (ind Dᶜ) + Rᶜ.indicator (ind D) := by
    funext x
    by_cases hR' : x ∈ R <;> by_cases hD' : x ∈ D <;>
      simp [ind, Set.mem_symmDiff, hR', hD']
  have hR' := invariantSigma_le μ u K _ hR
  have hmain := condExp_add ((ind_integrable μ hD.compl).indicator hR')
    ((ind_integrable μ hD).indicator hR'.compl) (invariantSigma μ u K)
  have ha := condExp_indicator (ind_integrable μ hD.compl) hR
  have hb := condExp_indicator (ind_integrable μ hD) hR.compl
  have hc := condProb_compl μ u K hD
  unfold condProb mean
  rw [he]
  refine hmain.trans ?_
  filter_upwards [ha, hb, hc] with x hxa hxb hxc
  rw [Pi.add_apply, hxa, hxb]
  by_cases hxR : x ∈ R
  · have hnc : x ∉ Rᶜ := by simpa using hxR
    rw [Set.indicator_of_mem hxR, Set.indicator_of_notMem hnc, add_zero, ite_eq_left hxR]
    exact hxc
  · have hc : x ∈ Rᶜ := hxR
    rw [Set.indicator_of_notMem hxR, Set.indicator_of_mem hc, zero_add, ite_eq_right hxR]

/-- On the good event, each of the three predictor failures has plane
conditional probability at most one tenth. -/
theorem good_conditional_failure {H K : Subgroup G} (hKH : K ≤ H)
    {D : Set X} (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ, x ∈ good μ u H K D →
      condProb μ u K (D ∆ majority μ u H D) x ≤ 1 / 10 := by
  classical
  let R := majority μ u H D
  have hR := (invariantSigma_anti μ u hKH) _ (majority_measurable μ u H D)
  filter_upwards [condProb_symmDiff_known μ u K hD hR, mean_sign μ u H hD,
    mean_sign μ u K hD] with x hxor hline hplane hg
  rw [hxor]
  by_cases hx : x ∈ R
  · rw [ite_eq_left hx]
    have hx' : 1 / 2 < condProb μ u H D x := hx
    have hn : mean μ u H (signValue D) x ≤ 0 := by linarith only [hline, hx']
    have h₁ := hg.1
    rw [abs_of_nonpos hn] at h₁
    have h₂ := (abs_lt.mp hg.2).2
    linarith only [h₁, h₂, hplane]
  · rw [ite_eq_right hx]
    have hx' : condProb μ u H D x ≤ 1 / 2 := le_of_not_gt hx
    have hn : 0 ≤ mean μ u H (signValue D) x := by linarith only [hline, hx']
    have h₁ := hg.1
    rw [abs_of_nonneg hn] at h₁
    have h₂ := (abs_lt.mp hg.2).1
    linarith only [h₁, h₂, hplane]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalMargins
