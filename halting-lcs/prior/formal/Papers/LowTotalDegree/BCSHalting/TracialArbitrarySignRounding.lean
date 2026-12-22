module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterMajorityNear
public import Papers.LowTotalDegree.BCSHalting.TracialInvariantSignCorrection
import Mathlib.Tactic

/-! Rounding the subgroup projection of an arbitrary sign pays at most
its squared Hilbert residual, with the sign fixed by the full subgroup. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignRounding

open Filter CenterSignRounding TracialMatrixQuotient TracialLimitFunctional
open TracialHilbertAction TracialQuotientAction TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterCanonicalSign TracialCenterSpectralCovariance
open TracialCenterMeanCoefficients TracialCenterMajorityNear TracialCenterCodeSeparation
open TracialCenterHamming TracialCenterHammingMetric HilbertSubgroupProjection
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

local notation "el" => signElement dim Ω Z
local notation "sv" => signVector dim Ω Z
local notation "U" => tracialIso dim Ω φ

set_option maxHeartbeats 900000 in
-- Compare the mean's trace against its own spectral sign, then use orthogonality.
include hΩ in
theorem round_projection (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G) (a : Signs dim Ω Z) :
    ∃ r : Signs dim Ω Z, (∀ g ∈ P, φ g * r.val * (φ g)⁻¹ = r.val) ∧
      hamming dim Ω Z a r ≤ ‖sv a - expectation U P (sv a)‖ ^ 2 := by
  obtain ⟨c, hc, hEq, hFix⟩ := invariant_conditional_majority dim Ω Z hΩ φ hPres P a
  let r := canonicalSign dim Ω Z hΩ c
  let m := q dim Ω (ofCoefficients dim Z c hc)
  have hInv (g : P) :
      exactAction dim (Ω : Filter ℕ) (φ.comp P.subtype) g (el r) = el r := by
    change exactAction dim (Ω : Filter ℕ) φ g.val (el r) = el r
    rw [signElement_conj dim Ω Z φ g.val r hPres]
    exact congrArg el (Subtype.ext (hFix g.val g.property))
  have hPair := TracialConditionalExpectation.expectation_pairing dim Ω hΩ
    (φ.comp P.subtype) (el a) (el r) hInv
  rw [signElement_star, ← hEq] at hPair
  have hPair' : mass dim Ω (el r * m) = mass dim Ω (el r * el a) := congrArg Complex.re hPair
  have hOpt := canonical_objective dim Ω Z hΩ hd c c hc hc
  change mass dim Ω (m * m) ≤ mass dim Ω (el r * m) at hOpt
  rw [hPair'] at hOpt
  have hStar : star m = m := by
    change star (q dim Ω (ofCoefficients dim Z c hc)) = _
    rw [TracialQuotientStar.star_q]
    congr 1
    exact Subtype.ext (funext fun i => (form_hermitian (Z i) (c i)).eq)
  have hNorm : ‖coeL2 dim Ω m‖ ^ 2 = mass dim Ω (m * m) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_lift, hStar]
    rfl
  have hProj : coeL2 dim Ω m = expectation U P (sv a) := by
    change coeL2 dim Ω (q dim Ω (ofCoefficients dim Z c hc)) = _
    rw [hEq, TracialConditionalExpectation.coe_expectation,
      ← subgroup_projection_eq dim Ω φ P]
    rfl
  have hUnit : ‖sv a‖ ^ 2 = 1 := by
    change ‖coeL2 dim Ω (el a)‖ ^ 2 = 1
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_lift, signElement_star, signElement_self,
      trace_one dim Ω hd]
    rfl
  have hPy := Submodule.norm_sq_eq_add_norm_sq_starProjection (sv a) (fixed U P)
  change ‖sv a‖ ^ 2 = ‖expectation U P (sv a)‖ ^ 2 +
    ‖(fixed U P)ᗮ.starProjection (sv a)‖ ^ 2 at hPy
  have hRes : (fixed U P)ᗮ.starProjection (sv a) = sv a - expectation U P (sv a) :=
    Submodule.starProjection_orthogonal_val _
  rw [hUnit, ← hProj, hRes, hNorm] at hPy
  refine ⟨r, hFix, ?_⟩
  rw [hamming_comm dim Ω Z, hamming, signElement_mul, negative_mass dim Ω hd]
  nlinarith only [hPy, hOpt, sq_nonneg ‖sv a - expectation U P (sv a)‖]

end Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignRounding
