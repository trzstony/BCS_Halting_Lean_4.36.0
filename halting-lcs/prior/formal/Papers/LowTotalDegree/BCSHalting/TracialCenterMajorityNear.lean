module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterCanonicalSign
public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
public import Papers.LowTotalDegree.BCSHalting.CenterSoftObjective
public import Papers.LowTotalDegree.BCSHalting.TracialExpectationBimodule
import Mathlib.Tactic

/-! A canonical invariant majority is nearest to the prediction sign
among invariant signs. Thus its distance from an invariant reference
sign is at most twice the predictor's disagreement. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterMajorityNear

open Filter Topology UniformSpace Matrix CenterSignRounding CenterSoftObjective
open TracialMatrixQuotient TracialLimitFunctional TracialCoordinateTrace TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterMeanCoefficients TracialCenterCodeSeparation
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterCanonicalSign
open TracialCenterHamming
open TracialUnitaryQuotient (GroupQuotient)
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z

theorem soft_star (f : ∀ i, J i → ℝ) (k : ℝ) :
    star (q dim Ω (softSeq dim Z f k)) = q dim Ω (softSeq dim Z f k) := by
  rw [TracialQuotientStar.star_q]
  congr 1
  apply Subtype.ext
  funext i
  exact (form_hermitian (Z i) _).eq

theorem approximate_objective (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1)
    {k : ℝ} (hk : 0 < k) :
    mass dim Ω (q dim Ω (ofCoefficients dim Z g hg) * q dim Ω (ofCoefficients dim Z f hf)) ≤
      mass dim Ω (q dim Ω (softSeq dim Z f k) * q dim Ω (ofCoefficients dim Z f hf)) + 4 / k := by
  rw [← (q dim Ω).map_mul, ← (q dim Ω).map_mul]
  apply le_of_tendsto_of_tendsto (mass_limit dim Ω _)
    ((mass_limit dim Ω _).add (tendsto_const_nhds (x := 4 / k)))
  filter_upwards [hd] with i hi
  change (τ dim i (form (Z i) (g i) * form (Z i) (f i))).re ≤
    (τ dim i (form (Z i) (fun j => CenterSoftSign.soft k (f i j)) * form (Z i) (f i))).re + 4 / k
  have h := finite_gain (Z i) hk (f i) (g i) (hg i)
  simp only [τ, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rw [Fintype.card_fin] at h
  have hi' : 0 < (dim i : ℝ) := by exact_mod_cast hi
  apply (div_le_div_of_nonneg_right h hi'.le).trans_eq
  rw [add_div, mul_div_cancel_right₀ _ hi'.ne']

set_option maxHeartbeats 1000000 in
-- Keep the limiting trace pairing on the same tracial Hilbert space.
theorem canonical_objective (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1) :
    mass dim Ω (q dim Ω (ofCoefficients dim Z g hg) * q dim Ω (ofCoefficients dim Z f hf)) ≤
      mass dim Ω (el (canonicalSign dim Ω Z hΩ f) * q dim Ω (ofCoefficients dim Z f hf)) := by
  let F := ofCoefficients dim Z f hf
  let x := signVector dim Ω Z (canonicalSign dim Ω Z hΩ f)
  let obj : L2 dim Ω → ℝ := fun z => (⟪z, dense dim Ω F⟫_ℂ).re
  have ho : Continuous obj := Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hT := (ho.continuousAt.tendsto.comp (canonical_tendsto dim Ω Z hΩ f)).comp
    (tendsto_add_atTop_nat 1)
  have hO (n : ℕ) : obj (dense dim Ω (softSeq dim Z f n)) =
      mass dim Ω (q dim Ω (softSeq dim Z f n) * q dim Ω F) := by
    change (⟪coeL2 dim Ω (q dim Ω (softSeq dim Z f n)), coeL2 dim Ω (q dim Ω F)⟫_ℂ).re = _
    rw [inner_lift, soft_star dim Ω Z f n]
    rfl
  have hx : obj x = mass dim Ω (el (canonicalSign dim Ω Z hΩ f) * q dim Ω F) := by
    change (⟪coeL2 dim Ω (el (canonicalSign dim Ω Z hΩ f)), coeL2 dim Ω (q dim Ω F)⟫_ℂ).re = _
    rw [inner_lift, signElement_star]
    rfl
  have hε : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hLimit : Tendsto (fun n : ℕ => obj (dense dim Ω (softSeq dim Z f (n + 1 : ℕ))) +
      4 / ((n : ℝ) + 1)) atTop
        (𝓝 (mass dim Ω (el (canonicalSign dim Ω Z hΩ f) * q dim Ω F))) := by
    have hT' : Tendsto (fun n : ℕ => obj (dense dim Ω (softSeq dim Z f (n + 1 : ℕ))))
        atTop (𝓝 (obj x)) := hT
    have h := hT'.add hε
    rwa [add_zero, hx] at h
  apply ge_of_tendsto hLimit
  apply Eventually.of_forall
  intro n
  change _ ≤ obj (dense dim Ω (softSeq dim Z f (n + 1 : ℕ))) + 4 / ((n : ℝ) + 1)
  rw [hO, Nat.cast_add, Nat.cast_one]
  exact approximate_objective dim Ω Z hd f g hf hg (by positivity)

theorem sign_objective (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (b : Signs dim Ω Z) :
    mass dim Ω (el b * q dim Ω (ofCoefficients dim Z f hf)) ≤
      mass dim Ω (el (canonicalSign dim Ω Z hΩ f) * q dim Ω (ofCoefficients dim Z f hf)) := by
  obtain ⟨Y, _, hLocal, hEq⟩ := sign_in_box dim Ω Z b
  choose g hg hY using hLocal
  have hRep : ofCoefficients dim Z g hg = Y := by
    apply Subtype.ext
    funext i
    exact (hY i).symm
  have hYe : q dim Ω Y = el b := Completion.coe_injective (E dim Ω) hEq
  simpa only [hRep, hYe] using canonical_objective dim Ω Z hΩ hd f g hf hg


variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

set_option maxHeartbeats 900000 in
-- Use the algebra-valued expectation with the actual subgroup action.
theorem majority_distance_near (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G) (a b : Signs dim Ω Z)
    (hb : ∀ g ∈ P, φ g * b.val * (φ g)⁻¹ = b.val) :
    ∃ r : Signs dim Ω Z, (∀ g ∈ P, φ g * r.val * (φ g)⁻¹ = r.val) ∧
      hamming dim Ω Z r b ≤ 2 * hamming dim Ω Z a b := by
  obtain ⟨f, hf, hMean, hFixed⟩ := invariant_conditional_majority dim Ω Z hΩ φ hPres P a
  let r := canonicalSign dim Ω Z hΩ f
  have hPair (c : Signs dim Ω Z) (hc : ∀ g ∈ P, φ g * c.val * (φ g)⁻¹ = c.val) :
      mass dim Ω (el c * q dim Ω (ofCoefficients dim Z f hf)) =
        mass dim Ω (el c * el a) := by
    rw [hMean]
    have hInv (g : P) : exactAction dim (Ω : Filter ℕ) (φ.comp P.subtype) g (el c) = el c := by
      change exactAction dim (Ω : Filter ℕ) φ g.val (el c) = el c
      rw [signElement_conj dim Ω Z φ g.val c hPres]
      exact congrArg (el) (Subtype.ext (hc g.val g.property))
    have h := TracialConditionalExpectation.expectation_pairing dim Ω hΩ
      (φ.comp P.subtype) (el a) (el c) hInv
    rw [signElement_star dim Ω Z c] at h
    exact congrArg Complex.re h
  have hOpt := sign_objective dim Ω Z hΩ hd f hf b
  change mass dim Ω (el b * q dim Ω (ofCoefficients dim Z f hf)) ≤
    mass dim Ω (el r * q dim Ω (ofCoefficients dim Z f hf)) at hOpt
  rw [hPair b hb, hPair r hFixed] at hOpt
  have hDist : hamming dim Ω Z r a ≤ hamming dim Ω Z b a := by
    unfold hamming
    rw [signElement_mul, signElement_mul, negative_mass dim Ω hd, negative_mass dim Ω hd]
    linarith
  refine ⟨r, hFixed, (hamming_triangle dim Ω Z hd r a b).trans ?_⟩
  rw [hamming_comm dim Ω Z b a] at hDist
  linarith

end Papers.LowTotalDegree.BCSHalting.TracialCenterMajorityNear
