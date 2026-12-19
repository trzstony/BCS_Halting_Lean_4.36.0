module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalMargins
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMarginMass
public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRWeakMass
import Mathlib.Tactic

/-! The finite three-row assembly on the original measurable-event model.
No choice of common finite model is made for the conditional means. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRParityRows

open MeasureTheory Filter Set
open ProbabilityBLRInvariantSigma ProbabilityBLRConditionalEvents
open ProbabilityBLRConditionalMargins ProbabilityBLRMaskedSigns
open ProbabilityBLRWeakMass ProbabilityBLRMarginMass
open scoped symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)

/-- The complement of the good event is covered by exactly the weak-line
and line/plane-margin exceptions. -/
theorem good_compl_bound (H K : Subgroup G) (D : Set X) :
    μ.real (good μ u H K D)ᶜ ≤ μ.real (weak μ u H D) + μ.real (margin μ u H K D) := by
  have h : (good μ u H K D)ᶜ ⊆ weak μ u H D ∪ margin μ u H K D := by
    intro x hx
    change ¬ (9 / 10 < _ ∧ _ < 1 / 10) at hx
    change |mean μ u H (signValue D) x| ≤ 9 / 10 ∨
      1 / 10 ≤ |mean μ u K (signValue D) x - mean μ u H (signValue D) x|
    by_cases hline : 9 / 10 < |mean μ u H (signValue D) x|
    · exact Or.inr (le_of_not_gt (fun hm => hx ⟨hline, hm⟩))
    · exact Or.inl (le_of_not_gt hline)
  exact (measureReal_mono h).trans (measureReal_union_le _ _)

/-- For any three original even-parity predictors on the same conditioning
plane, the corrected parity error has no mass on the common good event. -/
theorem parity_failure_le_exceptions (K H₁ H₂ H₃ : Subgroup G)
    (h₁ : K ≤ H₁) (h₂ : K ≤ H₂) (h₃ : K ≤ H₃)
    {D₁ D₂ D₃ : Set X} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hD₃ : MeasurableSet D₃) (hRaw : D₁ ∆ D₂ = D₃) :
    μ.real ((majority μ u H₁ D₁ ∆ majority μ u H₂ D₂) ∆ majority μ u H₃ D₃) ≤
      μ.real (good μ u H₁ K D₁)ᶜ + μ.real (good μ u H₂ K D₂)ᶜ +
        μ.real (good μ u H₃ K D₃)ᶜ := by
  let R₁ := majority μ u H₁ D₁
  let R₂ := majority μ u H₂ D₂
  let R₃ := majority μ u H₃ D₃
  let G₁ := good μ u H₁ K D₁
  let G₂ := good μ u H₂ K D₂
  let G₃ := good μ u H₃ K D₃
  let B := (R₁ ∆ R₂) ∆ R₃
  let S := B ∩ (G₁ ∩ (G₂ ∩ G₃))
  let U := G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ
  have hR₁ := (invariantSigma_anti μ u h₁) _ (majority_measurable μ u H₁ D₁)
  have hR₂ := (invariantSigma_anti μ u h₂) _ (majority_measurable μ u H₂ D₂)
  have hR₃ := (invariantSigma_anti μ u h₃) _ (majority_measurable μ u H₃ D₃)
  have hB : MeasurableSet[invariantSigma μ u K] B := (hR₁.symmDiff hR₂).symmDiff hR₃
  have hS : MeasurableSet[invariantSigma μ u K] S :=
    hB.inter ((good_measurable μ u h₁ D₁).inter
      ((good_measurable μ u h₂ D₂).inter (good_measurable μ u h₃ D₃)))
  have hS' := invariantSigma_le μ u K _ hS
  have hR₁' := invariantSigma_le μ u K _ hR₁
  have hR₂' := invariantSigma_le μ u K _ hR₂
  have hR₃' := invariantSigma_le μ u K _ hR₃
  have hCov : ∀ᵐ x ∂μ, x ∈ S → x ∈ (D₁ ∆ R₁) ∪ (D₂ ∆ R₂) ∪ (D₃ ∆ R₃) := by
    refine Eventually.of_forall fun x hx => ?_
    have hxB := hx.1
    change x ∈ (R₁ ∆ R₂) ∆ R₃ at hxB
    rw [← hRaw]
    simp only [Set.mem_symmDiff, Set.mem_union] at hxB ⊢
    tauto
  have hProb₁ : ∀ᵐ x ∂μ.restrict S, condProb μ u K (D₁ ∆ R₁) x ≤ 1 / 10 := by
    filter_upwards [ae_restrict_mem hS', ae_restrict_of_ae (good_conditional_failure μ u h₁ hD₁)]
      with x hx hp
    exact hp hx.2.1
  have hProb₂ : ∀ᵐ x ∂μ.restrict S, condProb μ u K (D₂ ∆ R₂) x ≤ 1 / 10 := by
    filter_upwards [ae_restrict_mem hS', ae_restrict_of_ae (good_conditional_failure μ u h₂ hD₂)]
      with x hx hp
    exact hp hx.2.2.1
  have hProb₃ : ∀ᵐ x ∂μ.restrict S, condProb μ u K (D₃ ∆ R₃) x ≤ 1 / 10 := by
    filter_upwards [ae_restrict_mem hS', ae_restrict_of_ae (good_conditional_failure μ u h₃ hD₃)]
      with x hx hp
    exact hp hx.2.2.2
  have hNull := three_failure_cover_null μ u K hS
    (hD₁.symmDiff hR₁') (hD₂.symmDiff hR₂') (hD₃.symmDiff hR₃') hCov hProb₁ hProb₂ hProb₃
  have hInc : B ⊆ S ∪ U := by
    intro x hx
    change (x ∈ B ∧ x ∈ G₁ ∧ x ∈ G₂ ∧ x ∈ G₃) ∨ ((x ∉ G₁ ∨ x ∉ G₂) ∨ x ∉ G₃)
    tauto
  have hBound := (measureReal_mono (μ := μ) hInc).trans (measureReal_union_le S U)
  rw [hNull, zero_add] at hBound
  exact hBound.trans ((measureReal_union_le (G₁ᶜ ∪ G₂ᶜ) G₃ᶜ).trans
    (add_le_add (measureReal_union_le G₁ᶜ G₂ᶜ) le_rfl))

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRParityRows
