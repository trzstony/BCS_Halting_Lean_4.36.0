module

public import Papers.LowTotalDegree.BCSHalting.TracialWeakMaskCovariance
public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
import Mathlib.Tactic

/-! The weak-set proof on an actual tracial center, using the angular
geometry for three explicit pairs of stabilizers. The common masked
projection and the two intersection estimates are derived here. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialWeakBoundAssembly

open Filter CenterSignRounding CenterWeakMask TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialCenterInvariantL2 TracialCenterSpectralCovariance
open TracialCenterCanonicalSign TracialCenterWeakMask TracialWeakMaskCovariance
open TracialCenterCodeSeparation TracialSignIndicators TracialCenterHamming
open TracialCenterInvariantL2 TracialSignSeparation TracialMajorityWeakMass
open TracialCenterMeanCoefficients HilbertSubgroupProjection
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

local notation "el" => signElement dim Ω Z
local notation "U" => tracialIso dim Ω φ
local notation "Neg" => fun a : Signs dim Ω Z => negative dim Ω (el a)

theorem sign_commute (a b : Signs dim Ω Z) : Commute (el a) (el b) := by
  change el a * el b = el b * el a
  rw [← signElement_mul, ← signElement_mul, mul_comm a b]

theorem positive_negative_commute {a b : E dim Ω} (h : Commute a b) :
    Commute (positiveEvent dim Ω a) (negative dim Ω b) := by
  have h' := (Commute.one_left (1 - b)).add_left ((Commute.one_right a).sub_right h)
  change (1 / 2 : ℂ) • (1 + a) * ((1 / 2 : ℂ) • (1 - b)) =
    (1 / 2 : ℂ) • (1 - b) * ((1 / 2 : ℂ) • (1 + a))
  simp only [smul_mul_assoc, mul_smul_comm, h'.eq]

theorem recover_sign (a : E dim Ω) : 1 - (negative dim Ω a + negative dim Ω a) = a := by
  unfold negative
  rw [← two_smul ℂ, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  abel

theorem sign_action_of_fix (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G)
    (a : Signs dim Ω Z) (ha : ∀ g ∈ P, φ g * a.val * (φ g)⁻¹ = a.val) :
    ∀ g ∈ P, exactAction dim (Ω : Filter ℕ) φ g (el a) = el a := by
  intro g hg
  rw [signElement_conj dim Ω Z φ g a hPres]
  exact congrArg (el) (Subtype.ext (ha g hg))

theorem masked_in_fixed {B a : E dim Ω} (P D : Subgroup G) (hPD : P ≤ D)
    (hB : ∀ g ∈ D, exactAction dim (Ω : Filter ℕ) φ g B = B)
    (ha : ∀ g ∈ P, exactAction dim (Ω : Filter ℕ) φ g a = a) :
    coeL2 dim Ω (B * a) ∈ fixed U P := by
  intro g hg
  calc
    _ = coeL2 dim Ω (exactAction dim (Ω : Filter ℕ) φ g (B * a)) :=
      action_coe dim Ω φ g (B * a)
    _ = _ := by rw [(exactAction dim (Ω : Filter ℕ) φ g).map_mul, hB g (hPD hg), ha g hg]

theorem positive_center_mem (a : Signs dim Ω Z) :
    coeL2 dim Ω (positiveEvent dim Ω (el a)) ∈ centerSpace dim Ω Z := by
  unfold positiveEvent
  rw [TracialConditionalExpectation.coeL2_smul, TracialConditionalExpectation.coeL2_add]
  exact (centerSpace dim Ω Z).smul_mem _
    ((centerSpace dim Ω Z).add_mem (one_mem_center dim Ω Z) (signVector_mem dim Ω Z a))

set_option maxHeartbeats 1600000 in
-- Combine the actual tracial operators and event estimates.
theorem weak_bound_from_angles
    (hPres : PreservesSigns dim Ω Z φ)
    (hErgodic : centerSpace dim Ω Z ⊓ fixed U ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (P Q D R S : Subgroup G) (hPD : P ≤ D) (hQD : Q ≤ D)
    (hMain : ‖(expectation U P).comp (expectation U Q) - expectation U D‖ ≤ 1 / 10000)
    (hAngleR : ‖(expectation U D).comp (expectation U R) - expectation U ⊤‖ ≤ 1 / 10000)
    (hAngleS : ‖(expectation U D).comp (expectation U S) - expectation U ⊤‖ ≤ 1 / 10000)
    (a b e f : Signs dim Ω Z)
    (ha : ∀ g ∈ P, φ g * a.val * (φ g)⁻¹ = a.val)
    (hb : ∀ g ∈ Q, φ g * b.val * (φ g)⁻¹ = b.val)
    (he : ∀ g ∈ R, φ g * e.val * (φ g)⁻¹ = e.val)
    (hf : ∀ g ∈ S, φ g * f.val * (φ g)⁻¹ = f.val)
    (hProd : a * b = e * f)
    (c : ∀ i, J i → ℝ) (hc : ∀ i j, |c i j| ≤ 1)
    (hMeanA : TracialConditionalExpectation.expectation dim Ω hΩ (φ.comp D.subtype) (el a) =
      q dim Ω (ofCoefficients dim Z c hc))
    (hMeanB : TracialConditionalExpectation.expectation dim Ω hΩ (φ.comp D.subtype) (el b) =
      q dim Ω (ofCoefficients dim Z c hc))
    {ε : ℝ} (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (heMass : mass dim Ω (Neg e) = ε) (hfMass : mass dim Ω (Neg f) = ε) :
    mass dim Ω (weakEvent dim Ω Z hΩ c) ≤ 800 * (1 / 10000 : ℝ) ^ 2 * ε := by
  let B := weakEvent dim Ω Z hΩ c
  let m := q dim Ω (ofCoefficients dim Z c hc)
  have hB := weak_isEvent dim Ω Z hΩ c
  have hBCenter := positive_center_mem dim Ω Z
    (canonicalSign dim Ω Z hΩ (fun i j => weakTransform (c i j)))
  have hBfix : ∀ g ∈ D, exactAction dim (Ω : Filter ℕ) φ g B = B := by
    intro g hg
    apply weak_event_conj dim Ω Z hΩ φ hPres g c c hc hc
    rw [← hMeanA]
    exact TracialConditionalExpectation.expectation_invariant dim Ω hΩ
      (φ.comp D.subtype) (el a) ⟨g, hg⟩
  have hBf : coeL2 dim Ω B ∈ fixed U D := by
    intro g hg
    calc
      _ = coeL2 dim Ω (exactAction dim (Ω : Filter ℕ) φ g B) := action_coe dim Ω φ g B
      _ = _ := congrArg (coeL2 dim Ω) (hBfix g hg)
  have hJoint (T : Subgroup G) (u : Signs dim Ω Z)
      (hθ : ‖(expectation U D).comp (expectation U T) - expectation U ⊤‖ ≤ 1 / 10000)
      (hFix : ∀ g ∈ T, φ g * u.val * (φ g)⁻¹ = u.val)
      (hMass : mass dim Ω (Neg u) = ε) :
      joint dim Ω B (Neg u) ≤ mass dim Ω B * ε +
        (1 / 10000) * Real.sqrt (mass dim Ω B * ε) := by
    have hEv := negative_sign_event dim Ω Z u
    have hCov := event_covariance_le dim Ω (fixed U D) (fixed U T) (fixed U ⊤)
      hd hB hEv (fixed_anti U le_top) (fixed_anti U le_top)
      (center_project_eq_mean dim Ω Z φ hPres hErgodic hd hB hBCenter)
      (center_project_eq_mean dim Ω Z φ hPres hErgodic hd hEv (negative_mem_center dim Ω Z u))
      hBf (negative_fixed dim Ω Z φ hPres T u hFix) hθ
    rw [hMass] at hCov
    exact intersection_le_of_covariance (mass_nonneg dim Ω hB) (by norm_num) hCov
  have hProd' : el a * el b = (1 - (Neg e + Neg e)) * (1 - (Neg f + Neg f)) := by
    rw [recover_sign, recover_sign, ← signElement_mul, ← signElement_mul, hProd]
  exact weak_mass_tracial dim Ω (fixed U P) (fixed U Q) (fixed U D)
    (fixed_anti U hPD) (fixed_anti U hQD) hMain hB
    (negative_sign_event dim Ω Z e) (negative_sign_event dim Ω Z f)
    (positive_negative_commute dim Ω (sign_commute dim Ω Z _ e))
    (positive_negative_commute dim Ω (sign_commute dim Ω Z _ f))
    (negative_commute dim Ω (sign_commute dim Ω Z e f))
    (signElement_star dim Ω Z a) (signElement_self dim Ω Z a)
    (signElement_star dim Ω Z b) (signElement_self dim Ω Z b)
    (sign_commute dim Ω Z a b) hProd'
    (masked_in_fixed dim Ω φ P D hPD hBfix (sign_action_of_fix dim Ω Z φ hPres P a ha))
    (masked_in_fixed dim Ω φ Q D hQD hBfix (sign_action_of_fix dim Ω Z φ hPres Q b hb))
    (masked_conditional_expectation dim Ω hΩ φ D (el a) B m hBfix hMeanA)
    (masked_conditional_expectation dim Ω hΩ φ D (el b) B m hBfix hMeanB)
    (weak_mask_norm_cap dim Ω Z hΩ c hc) hε hεsmall
    (hJoint R e hAngleR he heMass) (hJoint S f hAngleS hf hfMass)

end Papers.LowTotalDegree.BCSHalting.TracialWeakBoundAssembly
