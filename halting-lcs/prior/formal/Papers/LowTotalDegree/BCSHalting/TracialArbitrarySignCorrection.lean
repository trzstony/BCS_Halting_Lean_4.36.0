module

public import Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignRounding
import Mathlib.Tactic

/-! Rounding the subgroup projection of an arbitrary sign pays at most
its squared Hilbert residual, with the sign fixed by the full subgroup. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignCorrection

open Filter CenterSignRounding TracialMatrixQuotient TracialLimitFunctional
open TracialHilbertAction TracialQuotientAction TracialSignIndicators
open TracialCenterInvariantL2 TracialCenterCanonicalSign TracialCenterSpectralCovariance
open TracialCenterMeanCoefficients TracialCenterMajorityNear TracialCenterCodeSeparation
open TracialCenterHamming TracialCenterHammingMetric HilbertSubgroupProjection
open TracialInvariantSignCorrection TracialMajorityWeakMass TracialArbitrarySignRounding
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

theorem pair_defect_lipschitz (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hPres : PreservesSigns dim Ω Z φ) (g₁ g₂ g₃ : G) (a b : Signs dim Ω Z) :
    pairDefect dim Ω Z φ hPres g₁ g₂ g₃ a ≤
      pairDefect dim Ω Z φ hPres g₁ g₂ g₃ b + 3 * hamming dim Ω Z a b := by
  let C := conjugateSign dim Ω Z φ hPres
  have hM := hamming_mul_le dim Ω Z hd (C g₁ a) (C g₂ a) (C g₁ b) (C g₂ b)
  have h₁ := hamming_triangle dim Ω Z hd (C g₁ a * C g₂ a) (C g₁ b * C g₂ b) (C g₃ a)
  have h₂ := hamming_triangle dim Ω Z hd (C g₁ b * C g₂ b) (C g₃ b) (C g₃ a)
  dsimp [C] at hM h₁ h₂
  rw [conjugate_hamming, conjugate_hamming] at hM
  rw [conjugate_hamming, hamming_comm dim Ω Z b a] at h₂
  unfold pairDefect
  linarith only [hM, h₁, h₂]

set_option maxHeartbeats 950000 in
-- Keep the three transported signs in the original tracial algebra.
include hΩ in
/-- Step 4, including the constant-codeword branch above the small-defect threshold. -/
theorem reduce_arbitrary_correction (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G) (g₁ g₂ g₃ : G)
    (smallCorrection : ∀ x : Signs dim Ω Z, x ∈ invariantSigns dim Ω Z φ hPres P →
      pairDefect dim Ω Z φ hPres g₁ g₂ g₃ x ≤ 1 / 100 →
      ∃ y, y ∈ invariantSigns dim Ω Z φ hPres P ∧
        pairDefect dim Ω Z φ hPres g₁ g₂ g₃ y = 0 ∧
        hamming dim Ω Z x y ≤ 3 * pairDefect dim Ω Z φ hPres g₁ g₂ g₃ x)
    (a : Signs dim Ω Z) :
    ∃ y, y ∈ invariantSigns dim Ω Z φ hPres P ∧
      pairDefect dim Ω Z φ hPres g₁ g₂ g₃ y = 0 ∧
      hamming dim Ω Z a y ≤
        100 * pairDefect dim Ω Z φ hPres g₁ g₂ g₃ a +
          301 * ‖sv a - expectation U P (sv a)‖ ^ 2 := by
  let ρ := pairDefect dim Ω Z φ hPres g₁ g₂ g₃
  obtain ⟨r, hFix, hNear⟩ := round_projection dim Ω Z hΩ φ hd hPres P a
  have hR : r ∈ invariantSigns dim Ω Z φ hPres P := fun g hg => Subtype.ext (hFix g hg)
  have hL := pair_defect_lipschitz dim Ω Z φ hd hPres g₁ g₂ g₃ r a
  rw [hamming_comm dim Ω Z r a] at hL
  change ρ r ≤ ρ a + 3 * hamming dim Ω Z a r at hL
  have hρ (x : Signs dim Ω Z) : 0 ≤ ρ x := hamming_nonneg dim Ω Z _ _
  by_cases hSmall : ρ r ≤ 1 / 100
  · obtain ⟨y, hY, hZero, hMove⟩ := smallCorrection r hR hSmall
    have ht := hamming_triangle dim Ω Z hd a r y
    have hd₀ := hamming_nonneg dim Ω Z a r
    exact ⟨y, hY, hZero, by linarith only [ht, hMove, hL, hNear, hρ a, hd₀]⟩
  · have hOne (g : G) : conjugateSign dim Ω Z φ hPres g 1 = 1 := by
      apply Subtype.ext
      change φ g * 1 * (φ g)⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
    have hZ : ρ 1 = 0 := by
      unfold ρ pairDefect
      rw [hOne, hOne, hOne, mul_one, hamming_eq_sq, sub_self, norm_zero]
      norm_num
    have hD : hamming dim Ω Z r 1 ≤ 1 :=
      event_mass_le_one dim Ω hd (negative_sign_event dim Ω Z (r * 1))
    have ht := hamming_triangle dim Ω Z hd a r (1 : Signs dim Ω Z)
    refine ⟨1, fun g _ => hOne g, hZ, ?_⟩
    linarith only [hSmall, hD, ht, hL, hNear]

end Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignCorrection
