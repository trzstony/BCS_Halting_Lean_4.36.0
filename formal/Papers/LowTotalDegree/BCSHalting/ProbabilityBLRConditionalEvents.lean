module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRInvariantSigma
import Mathlib.Tactic

/-! The majority operation and conditional union bound for actual measurable
negative events. All assertions retain their probability-space integrals. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalEvents

open MeasureTheory Filter Set ProbabilityBLRInvariantSigma
open scoped MeasureTheory symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] (u : G →* Equiv.Perm X) (H : Subgroup G)

/-- Numerical indicator of an event. -/
def ind (D : Set X) : X → ℝ := D.indicator (fun _ => 1)

/-- Conditional probability given the subgroup-invariant sigma-algebra. -/
def condProb (D : Set X) : X → ℝ := mean μ u H (ind D)

/-- The negative event of conditional majority. The zero-sign tie is
assigned the positive sign, exactly as in the manuscript. -/
def majority (D : Set X) : Set X := {x | 1 / 2 < condProb μ u H D x}

theorem ind_integrable {D : Set X} (hD : MeasurableSet D) : Integrable (ind D) μ :=
  (integrable_const (1 : ℝ)).indicator hD

omit [IsProbabilityMeasure μ] in
theorem condProb_integrable (D : Set X) : Integrable (condProb μ u H D) μ :=
  integrable_condExp

omit [IsProbabilityMeasure μ] in
theorem condProb_measurable (D : Set X) :
    Measurable[invariantSigma μ u H] (condProb μ u H D) :=
  mean_measurable μ u H (ind D)

omit [IsProbabilityMeasure μ] in
theorem majority_measurable (D : Set X) :
    MeasurableSet[invariantSigma μ u H] (majority μ u H D) :=
  (condProb_measurable μ u H D) measurableSet_Ioi

/-- The actual probability of a failure on an invariant event is the integral
of its conditional probability over that event. -/
theorem condProb_integral {D S : Set X} (hD : MeasurableSet D)
    (hS : MeasurableSet[invariantSigma μ u H] S) :
    ∫ x in S, condProb μ u H D x ∂μ = μ.real (S ∩ D) := by
  unfold condProb mean
  rw [setIntegral_condExp (invariantSigma_le μ u H) (ind_integrable μ hD) hS]
  rw [ind, setIntegral_indicator hD, setIntegral_const, smul_eq_mul, mul_one]

/-- Complementary events have complementary conditional probabilities. -/
theorem condProb_compl {D : Set X} (hD : MeasurableSet D) :
    condProb μ u H Dᶜ =ᵐ[μ] fun x => 1 - condProb μ u H D x := by
  have he : ind Dᶜ = (fun _ => 1) - ind D := by
    funext x
    by_cases hx : x ∈ D
    · have hx' : x ∉ Dᶜ := by simpa using hx
      simp only [ind, Set.indicator_of_mem hx, Set.indicator_of_notMem hx',
        Pi.sub_apply, sub_self]
    · have hx' : x ∈ Dᶜ := hx
      simp only [ind, Set.indicator_of_notMem hx, Set.indicator_of_mem hx',
        Pi.sub_apply, sub_zero]
  unfold condProb mean
  rw [he]
  refine (condExp_sub (integrable_const (1 : ℝ)) (ind_integrable μ hD) _).trans ?_
  rw [condExp_const (invariantSigma_le μ u H)]
  exact EventuallyEq.rfl

/-- Conditional probabilities do not leave the unit interval. -/
theorem condProb_unit {D : Set X} (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ, 0 ≤ condProb μ u H D x ∧ condProb μ u H D x ≤ 1 := by
  have hn : 0 ≤ᵐ[μ] ind D := Eventually.of_forall fun x => by
    by_cases hx : x ∈ D
    · simp [ind, hx]
    · simp [ind, hx]
  have hu : ind D ≤ᵐ[μ] (fun _ => 1) := Eventually.of_forall fun x => by
    by_cases hx : x ∈ D
    · simp [ind, hx]
    · simp [ind, hx]
  have hc := condExp_mono (m := invariantSigma μ u H) (ind_integrable μ hD)
    (integrable_const (1 : ℝ)) hu
  rw [condExp_const (invariantSigma_le μ u H)] at hc
  exact (condExp_nonneg (m := invariantSigma μ u H) hn).and hc

/-- A conditional lower bound is inherited by actual normalized event masses. -/
theorem mass_lower_of_condProb {D S : Set X} (hD : MeasurableSet D)
    (hS : MeasurableSet[invariantSigma μ u H] S) {c : ℝ}
    (h : ∀ᵐ x ∂μ.restrict S, c ≤ condProb μ u H D x) :
    c * μ.real S ≤ μ.real (S ∩ D) := by
  have hInt := setIntegral_mono_ae_restrict (integrable_const c).integrableOn
    (condProb_integrable μ u H D).integrableOn h
  rw [setIntegral_const, smul_eq_mul, condProb_integral μ u H hD hS] at hInt
  rwa [mul_comm] at hInt

/-- A conditional upper bound is inherited by actual normalized event masses. -/
theorem mass_upper_of_condProb {D S : Set X} (hD : MeasurableSet D)
    (hS : MeasurableSet[invariantSigma μ u H] S) {c : ℝ}
    (h : ∀ᵐ x ∂μ.restrict S, condProb μ u H D x ≤ c) :
    μ.real (S ∩ D) ≤ c * μ.real S := by
  have hInt := setIntegral_mono_ae_restrict (condProb_integrable μ u H D).integrableOn
    (integrable_const c).integrableOn h
  rw [setIntegral_const, smul_eq_mul, condProb_integral μ u H hD hS] at hInt
  rwa [mul_comm] at hInt

/-- Conditional majority is within twice the original disagreement from
any fixed sign. This is the exact manuscript factor two. -/
theorem majority_near {A D : Set X} (hA : MeasurableSet[invariantSigma μ u H] A)
    (hD : MeasurableSet D) :
    μ.real (A ∆ majority μ u H D) ≤ 2 * μ.real (A ∆ D) := by
  let R := majority μ u H D
  have hR := majority_measurable μ u H D
  have hRa := hR.diff hA
  have hAr := hA.diff hR
  have hR' := invariantSigma_le μ u H _ hR
  have hA' := invariantSigma_le μ u H _ hA
  have hE1 : ∀ᵐ x ∂μ.restrict (R \ A), 1 / 2 ≤ condProb μ u H D x := by
    filter_upwards [ae_restrict_mem (invariantSigma_le μ u H _ hRa)] with x hx
    exact le_of_lt hx.1
  have hE2 : ∀ᵐ x ∂μ.restrict (A \ R), 1 / 2 ≤ condProb μ u H Dᶜ x := by
    filter_upwards [ae_restrict_mem (invariantSigma_le μ u H _ hAr),
      ae_restrict_of_ae (condProb_compl μ u H hD)] with x hx he
    have hp : condProb μ u H D x ≤ 1 / 2 := le_of_not_gt hx.2
    linarith only [hp, he]
  have hh₁ := mass_lower_of_condProb μ u H hD hRa hE1
  have hh₂ := mass_lower_of_condProb μ u H hD.compl hAr hE2
  have hi₁ : (R \ A) ∩ D ⊆ D \ A := fun _ hx => ⟨hx.2, hx.1.2⟩
  have hi₂ : (A \ R) ∩ Dᶜ ⊆ A \ D := fun _ hx => ⟨hx.1.1, hx.2⟩
  have h₁ := (hh₁.trans (measureReal_mono (μ := μ) hi₁))
  have h₂ := (hh₂.trans (measureReal_mono (μ := μ) hi₂))
  change μ.real (A ∆ R) ≤ _
  rw [measureReal_symmDiff_eq hA' hR', measureReal_symmDiff_eq hA' hD]
  linarith only [h₁, h₂]

/-- Finite parity-cover argument. On an invariant test atom where each of
three failures has conditional probability at most 1/10, the three failures
cannot cover any positive probability of that atom. -/
theorem three_failure_cover_null {S D E F : Set X}
    (hS : MeasurableSet[invariantSigma μ u H] S)
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hCover : ∀ᵐ x ∂μ, x ∈ S → x ∈ D ∪ E ∪ F)
    (h₁ : ∀ᵐ x ∂μ.restrict S, condProb μ u H D x ≤ 1 / 10)
    (h₂ : ∀ᵐ x ∂μ.restrict S, condProb μ u H E x ≤ 1 / 10)
    (h₃ : ∀ᵐ x ∂μ.restrict S, condProb μ u H F x ≤ 1 / 10) : μ.real S = 0 := by
  have hCover' : S ≤ᵐ[μ] (S ∩ D) ∪ (S ∩ E) ∪ (S ∩ F) :=
    hCover.mono fun x hx hxS => by
      rcases hx hxS with (hxD | hxE) | hxF
      · exact Or.inl (Or.inl ⟨hxS, hxD⟩)
      · exact Or.inl (Or.inr ⟨hxS, hxE⟩)
      · exact Or.inr ⟨hxS, hxF⟩
  have hM := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hCover')
  have hU := measureReal_union_le (μ := μ) ((S ∩ D) ∪ (S ∩ E)) (S ∩ F)
  have hU₂ := measureReal_union_le (μ := μ) (S ∩ D) (S ∩ E)
  have hD₁ := mass_upper_of_condProb μ u H hD hS h₁
  have hE₂ := mass_upper_of_condProb μ u H hE hS h₂
  have hF₃ := mass_upper_of_condProb μ u H hF hS h₃
  change μ.real S ≤ μ.real ((S ∩ D) ∪ (S ∩ E) ∪ (S ∩ F)) at hM
  have hsum : μ.real S ≤ (1 / 10 : ℝ) * μ.real S + (1 / 10 : ℝ) * μ.real S +
      (1 / 10 : ℝ) * μ.real S :=
    (hM.trans (hU.trans (add_le_add hU₂ le_rfl))).trans (add_le_add (add_le_add hD₁ hE₂) hF₃)
  by_contra hzero
  have hp : 0 < μ.real S :=
    lt_of_le_of_ne (measureReal_nonneg (μ := μ) (s := S)) (fun he => hzero he.symm)
  have hle : μ.real S ≤ (3 / 10 : ℝ) * μ.real S := hsum.trans_eq (by ring)
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left hp (by norm_num))

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalEvents
