module

public import Papers.LowTotalDegree.BCSHalting.TracialPOneSignRounding
public import Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignCorrection
import Mathlib.Tactic

/-! The actual finite-generator form of Step 4, including both defect
branches, conditional only on the invariant small-defect correction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialPOneSignCorrection

open Filter CenterSignRounding TracialUnitaryQuotient TracialCenterInvariantL2
open TracialCenterHamming TracialCenterHammingMetric TracialInvariantSignCorrection
open TracialCenterCodeSeparation TracialMajorityWeakMass
open TracialPOneSignRounding TracialArbitrarySignCorrection
open EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable (n : ℕ) (φ : CoordGroup n →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns (G := CoordGroup n) dim Ω Z φ)
variable (g₁ g₂ g₃ : CoordGroup n)

local notation "S" => Signs dim Ω Z
local notation "hdist" => hamming dim Ω Z
local notation "C" => conjugateSign (G := CoordGroup n) dim Ω Z φ hPres
local notation "inv" => invariantSigns (G := CoordGroup n) dim Ω Z φ hPres (ColumnZero n)
local notation "ρ" => pairDefect (G := CoordGroup n) dim Ω Z φ hPres g₁ g₂ g₃

set_option maxHeartbeats 1100000 in
-- Use the actual rounded sign and the manuscript's large-defect branch.
include hΩ in
theorem actual_arbitrary_correction (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (smallCorrection : ∀ x : S, x ∈ inv → ρ x ≤ 1 / 100 →
      ∃ y, y ∈ inv ∧ ρ y = 0 ∧ hdist x y ≤ 3 * ρ x)
    (a : S) {η : ℝ} (hη : ∀ s : POneLetter (n + 1), hdist (C (columnGenerator n s).val a) a ≤ η)
    (hη₀ : 0 ≤ η) :
    ∃ y, y ∈ inv ∧ ρ y = 0 ∧ hdist a y ≤ 100 * ρ a + 1204 * (pOneFactor n : ℝ) ^ 2 * η := by
  obtain ⟨r, hr, hNear⟩ := round_actual_column dim Ω Z hΩ n φ hPres hd a hη hη₀
  rw [BinaryCoordinateStabilizer.line_fixColumn] at hr
  have hR : r ∈ inv := fun g hg => Subtype.ext (hr g hg)
  have hL := pair_defect_lipschitz dim Ω Z φ hd hPres g₁ g₂ g₃ r a
  rw [hamming_comm dim Ω Z r a] at hL
  have hρ : 0 ≤ ρ a := hamming_nonneg dim Ω Z _ _
  have hd₀ := hamming_nonneg dim Ω Z a r
  by_cases hSmall : ρ r ≤ 1 / 100
  · obtain ⟨y, hy, hZero, hMove⟩ := smallCorrection r hR hSmall
    have ht := hamming_triangle dim Ω Z hd a r y
    exact ⟨y, hy, hZero, by linarith only [ht, hMove, hL, hNear, hρ, hd₀]⟩
  · have hOne (g : CoordGroup n) : C g 1 = 1 := by
      apply Subtype.ext
      change φ g * 1 * (φ g)⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
    have hZ : ρ 1 = 0 := by
      unfold pairDefect
      rw [hOne, hOne, hOne, mul_one, hamming_eq_sq, sub_self, norm_zero]
      norm_num
    have hD : hdist r 1 ≤ 1 :=
      event_mass_le_one dim Ω hd (negative_sign_event dim Ω Z (r * 1))
    have ht := hamming_triangle dim Ω Z hd a r (1 : S)
    exact ⟨1, fun g _ => hOne g, hZ, by linarith only [hSmall, hD, ht, hL, hNear]⟩

end Papers.LowTotalDegree.BCSHalting.TracialPOneSignCorrection
