module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSoftLimit
public import Papers.LowTotalDegree.BCSHalting.TracialCenterCodeSeparation
import Mathlib.Tactic

/-! Exact covariance of the canonical sign in the internal tracial
center. In particular the manuscript's majority is a genuine invariant
sign, even if an entire positive-mass part of its mean is zero. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterCanonicalSign

open Filter Topology UniformSpace CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialCenterInvariantL2
open TracialCenterMeanCoefficients TracialCenterCodeSeparation
open TracialCenterSpectralCovariance TracialCenterSoftEnergy TracialCenterSoftLimit CenterSoftSign
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)

def canonicalSign (f : ∀ i, J i → ℝ) : Signs dim Ω Z :=
  (exists_soft_sign dim Ω Z hΩ f).choose

theorem canonical_tendsto (f : ∀ i, J i → ℝ) :
    Tendsto (fun n : ℕ => dense dim Ω (softSeq dim Z f n))
      atTop (𝓝 (signVector dim Ω Z (canonicalSign dim Ω Z hΩ f))) :=
  (exists_soft_sign dim Ω Z hΩ f).choose_spec

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

set_option maxHeartbeats 700000 in
-- Relate conjugation in the quotient to the completed tracial action.
theorem canonical_conjugate (hPres : PreservesSigns dim Ω Z φ) (g : G)
    (f h : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1)
    (hEq : exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (ofCoefficients dim Z f hf)) =
      q dim Ω (ofCoefficients dim Z h hh)) :
    φ g * (canonicalSign dim Ω Z hΩ f).val * (φ g)⁻¹ =
      (canonicalSign dim Ω Z hΩ h).val := by
  have hLift (n : ℕ) : tracialIso dim Ω φ g (dense dim Ω (softSeq dim Z f n)) =
      dense dim Ω (softSeq dim Z h n) := by
    have hCov := transform_covariant dim Ω Z φ g f h hf hh (soft n)
      (fun x _ => soft_abs n x) n (Nat.cast_nonneg n) (soft_lipschitz (Nat.cast_nonneg n)) hEq
    calc
      _ = coeL2 dim Ω (exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (softSeq dim Z f n))) :=
        action_coe dim Ω φ g (q dim Ω (softSeq dim Z f n))
      _ = _ := congrArg (coeL2 dim Ω) hCov
  have hT₁ := ((tracialIso dim Ω φ g).continuous.tendsto _).comp
    (canonical_tendsto dim Ω Z hΩ f)
  have hT₂ : Tendsto (fun n : ℕ => dense dim Ω (softSeq dim Z h n)) atTop
      (𝓝 (tracialIso dim Ω φ g (signVector dim Ω Z (canonicalSign dim Ω Z hΩ f)))) :=
    hT₁.congr hLift
  have hL := tendsto_nhds_unique hT₂ (canonical_tendsto dim Ω Z hΩ h)
  rw [signVector_conj dim Ω Z φ g (canonicalSign dim Ω Z hΩ f) hPres] at hL
  let a := canonicalSign dim Ω Z hΩ f
  let b := canonicalSign dim Ω Z hΩ h
  let c : Signs dim Ω Z := ⟨φ g * a.val * (φ g)⁻¹, hPres g _ a.property⟩
  have hc : c = b := by
    apply signElement_injective dim Ω Z
    apply Completion.coe_injective (E dim Ω)
    exact hL
  exact congrArg (fun d : Signs dim Ω Z => d.val) hc

/-- Conditional majority of one center sign on a subgroup is again
an actual center sign, which is fixed under that subgroup. -/
theorem invariant_conditional_majority (hPres : PreservesSigns dim Ω Z φ)
    (P : Subgroup G) (a : Signs dim Ω Z) :
    ∃ (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1),
      q dim Ω (ofCoefficients dim Z f hf) = TracialConditionalExpectation.expectation dim Ω hΩ
        (φ.comp P.subtype) (signElement dim Ω Z a) ∧
      ∀ g ∈ P, φ g * (canonicalSign dim Ω Z hΩ f).val * (φ g)⁻¹ =
        (canonicalSign dim Ω Z hΩ f).val := by
  obtain ⟨Y, f, hf, hY, hMean⟩ := projected_sign_coefficients dim Ω Z φ hΩ hPres P a
  have hRep : ofCoefficients dim Z f hf = Y := by
    apply Subtype.ext
    funext i
    exact (hY i).symm
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hRep]
    exact hMean
  · intro g hg
    apply canonical_conjugate dim Ω Z hΩ φ hPres g f f hf hf
    rw [hRep, hMean]
    exact TracialConditionalExpectation.expectation_invariant dim Ω hΩ
      (φ.comp P.subtype) (signElement dim Ω Z a) ⟨g, hg⟩

end Papers.LowTotalDegree.BCSHalting.TracialCenterCanonicalSign
