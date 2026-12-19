module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRConditionalEvents
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic

/-! The actual masked sign vectors used in §7. The identities below work
on arbitrary spatial probability spaces, using invariant-event masks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns

open MeasureTheory Filter Set ProbabilityBLRAngle ProbabilityBLRInvariantSigma
open ProbabilityBLRConditionalEvents HilbertSubgroupProjection
open scoped MeasureTheory InnerProductSpace symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Turn a negative event into its original ±1 sign. -/
def signValue (D : Set X) : X → ℝ := (fun _ => 1) - (2 : ℝ) • ind D

omit [MeasurableSpace X] in
theorem signValue_mem (D : Set X) {x : X} (hx : x ∈ D) : signValue D x = -1 := by
  norm_num [signValue, ind, hx]

omit [MeasurableSpace X] in
theorem signValue_notMem (D : Set X) {x : X} (hx : x ∉ D) : signValue D x = 1 := by
  simp [signValue, ind, hx]

theorem signValue_memLp {D : Set X} (hD : MeasurableSet D) : MemLp (signValue D) 2 μ := by
  have h := (memLp_const (p := 2) (μ := μ) (1 : ℝ)).indicator hD.nullMeasurableSet
  exact (memLp_const (p := 2) (μ := μ) (1 : ℝ)).sub (h.const_smul (2 : ℝ))

theorem signValue_integrable {D : Set X} (hD : MeasurableSet D) :
    Integrable (signValue D) μ :=
  memLp_one_iff_integrable.mp ((signValue_memLp μ hD).mono_exponent one_le_two)

/-- The §7 masked predictor, as a vector of the original L² space. -/
def masked {B D : Set X} (hB : MeasurableSet B) (hD : MeasurableSet D) : Lp ℝ 2 μ :=
  ((signValue_memLp μ hD).indicator hB.nullMeasurableSet).toLp (B.indicator (signValue D))

/-- Projection vectors use their actual sign representatives. -/
theorem masked_ae {B D : Set X} (hB : MeasurableSet B) (hD : MeasurableSet D) :
    masked μ hB hD =ᵐ[μ] B.indicator (signValue D) :=
  ((signValue_memLp μ hD).indicator hB.nullMeasurableSet).coeFn_toLp

omit [MeasurableSpace X] in
private theorem indicator_mul_sign (B D E : Set X) (x : X) :
    B.indicator (signValue D) x * B.indicator (signValue E) x =
      B.indicator (signValue (D ∆ E)) x := by
  by_cases hB : x ∈ B
  · have hΔ : x ∈ D ∆ E ↔ (x ∈ D ∧ x ∉ E) ∨ (x ∈ E ∧ x ∉ D) := Set.mem_symmDiff
    by_cases hD : x ∈ D <;> by_cases hE : x ∈ E <;>
      norm_num [hB, signValue, ind, hD, hE, hΔ]
  · simp [hB]

/-- The inner product remembers exactly the parity-error event inside
the mask. It is not a product-independence approximation. -/
theorem masked_inner {B D E : Set X} (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hE : MeasurableSet E) :
    ⟪masked μ hB hD, masked μ hB hE⟫_ℝ = μ.real B - 2 * μ.real (B ∩ (D ∆ E)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x in B, signValue (D ∆ E) x ∂μ := by
      rw [← integral_indicator hB]
      apply integral_congr_ae
      filter_upwards [masked_ae μ hB hD, masked_ae μ hB hE] with x hx hy
      rw [hx, hy]
      rw [Real.inner_apply]
      exact indicator_mul_sign B D E x
    _ = _ := by
      change (∫ x in B, (1 : ℝ) - ((2 : ℝ) • ind (D ∆ E)) x ∂μ) = _
      rw [integral_sub (integrable_const (μ := μ) (1 : ℝ)).integrableOn
        ((ind_integrable μ (hD.symmDiff hE)).smul (2 : ℝ)).integrableOn,
        setIntegral_const]
      simp only [Pi.smul_apply]
      rw [integral_smul, ind, setIntegral_indicator (hD.symmDiff hE), setIntegral_const]
      simp only [smul_eq_mul, mul_one]

theorem masked_sq {B D : Set X} (hB : MeasurableSet B) (hD : MeasurableSet D) :
    ‖masked μ hB hD‖ ^ 2 = μ.real B := by
  rw [← real_inner_self_eq_norm_sq, masked_inner μ hB hD hD]
  simp

/-- The real sign distance and the Hamming measure agree exactly. -/
theorem square_distance {D E : Set X} (hD : MeasurableSet D) (hE : MeasurableSet E) :
    ‖masked μ MeasurableSet.univ hD - masked μ MeasurableSet.univ hE‖ ^ 2 =
      4 * μ.real (D ∆ E) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    ← real_inner_comm (masked μ MeasurableSet.univ hE) (masked μ MeasurableSet.univ hD),
    masked_inner μ MeasurableSet.univ hD hD, masked_inner μ MeasurableSet.univ hE hE,
    masked_inner μ MeasurableSet.univ hD hE]
  simp only [symmDiff_self, Set.univ_inter, Set.bot_eq_empty, measureReal_empty, mul_zero, sub_zero]
  ring

variable {G : Type*} [Group G] (u : G →* Equiv.Perm X)
variable (hu : ∀ g : G, MeasurePreserving (u g) μ μ)

/-- A mask and sign invariant under the given subgroup determine a fixed vector. -/
theorem masked_fixed (H : Subgroup G) {B D : Set X}
    (hB : MeasurableSet[invariantSigma μ u H] B)
    (hD : MeasurableSet[invariantSigma μ u H] D) :
    masked μ (invariantSigma_le μ u H _ hB) (invariantSigma_le μ u H _ hD) ∈
      fixed (koopman μ u hu) H := by
  rw [fixed_eq_lpMeas μ u hu H]
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨B.indicator (signValue D), ?_, masked_ae μ _ _⟩
  have hmD : Measurable[invariantSigma μ u H] (ind D) := measurable_const.indicator hD
  exact (((measurable_const.sub (hmD.const_smul (2 : ℝ))).indicator hB).stronglyMeasurable)

/-- The conditional mean of a sign is one minus twice its negative-event
conditional probability. -/
theorem mean_sign (H : Subgroup G) {D : Set X} (hD : MeasurableSet D) :
    mean μ u H (signValue D) =ᵐ[μ] fun x => 1 - 2 * condProb μ u H D x := by
  unfold signValue mean condProb
  refine (condExp_sub (integrable_const (1 : ℝ))
    ((ind_integrable μ hD).smul (2 : ℝ)) _).trans ?_
  rw [condExp_const (invariantSigma_le μ u H)]
  filter_upwards [condExp_smul (μ := μ) (2 : ℝ) (ind D) (invariantSigma μ u H)] with x hx
  rw [Pi.sub_apply, hx, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Masked conditional expectation commutes with the very same invariant
mask and retains the original conditional mean of the predicted sign. -/
theorem masked_projection_ae (H : Subgroup G) {B D : Set X}
    (hB : MeasurableSet[invariantSigma μ u H] B) (hD : MeasurableSet D) :
    expectation (koopman μ u hu) H (masked μ (invariantSigma_le μ u H _ hB) hD) =ᵐ[μ]
      B.indicator (mean μ u H (signValue D)) := by
  have hf := (signValue_memLp μ hD).indicator (invariantSigma_le μ u H _ hB).nullMeasurableSet
  exact (mean_eq_expectation_ae μ u hu H hf).symm.trans
    (condExp_indicator (signValue_integrable μ hD) hB)

/-- The weak-line mask bounds the squared norm of the common projection by
0.81 times the probability of the weak event. -/
theorem masked_projection_sq_le (H : Subgroup G) {B D : Set X}
    (hB : MeasurableSet[invariantSigma μ u H] B) (hD : MeasurableSet D)
    (hWeak : ∀ x ∈ B, |mean μ u H (signValue D) x| ≤ 9 / 10) :
    ‖expectation (koopman μ u hu) H (masked μ (invariantSigma_le μ u H _ hB) hD)‖ ^ 2 ≤
      (81 / 100 : ℝ) * μ.real B := by
  let z := expectation (koopman μ u hu) H (masked μ (invariantSigma_le μ u H _ hB) hD)
  change ‖z‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hB' := invariantSigma_le μ u H _ hB
  have hI : ∫ x, B.indicator (fun _ => (81 / 100 : ℝ)) x ∂μ =
      (81 / 100 : ℝ) * μ.real B := by
    rw [integral_indicator hB', setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hI]
  refine integral_mono_ae (L2.integrable_inner z z)
    ((integrable_const (81 / 100 : ℝ)).indicator hB') ?_
  filter_upwards [masked_projection_ae μ u hu H hB hD] with x hx
  change z x = _ at hx
  rw [hx]
  by_cases hb : x ∈ B
  · have hh := hWeak x hb
    simp only [Set.indicator_of_mem hb, RCLike.inner_apply, conj_trivial] 
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) hh, sq_abs (mean μ u H (signValue D) x)]
  · simp [hb]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
