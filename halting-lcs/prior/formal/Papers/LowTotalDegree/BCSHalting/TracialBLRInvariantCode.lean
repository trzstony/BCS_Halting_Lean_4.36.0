module

public import Papers.LowTotalDegree.BCSHalting.TracialBinaryRows
public import Papers.LowTotalDegree.BCSHalting.TracialBinaryCode
import Mathlib.Tactic

/-! Iterate the concrete column-sign contraction, rather than assuming
existence of an exact codeword or an abstract correction operator. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBLRInvariantCode

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows
open BinaryLinearElementary BinarySpanAngle BinaryFrameTransitivity
open CorrectedCodeMatrixAction TracialCenterInvariantL2 TracialCenterHamming
open TracialUnitaryQuotient TracialBinaryOrbit TracialInvariantSignCorrection
open TracialBinaryRows TracialBinaryCode TracialHilbertAction HilbertSubgroupProjection

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "V" => Columns (I := I)
local notation "S" => Signs dim Ω Z
local notation "k" => binaryGL (I := I) (A := A)
local notation "P" => spanStabilizer (I := I) (A := A)

set_option maxHeartbeats 1500000 in
-- Rewrite the selected transport representatives in the metric iteration.
theorem correction_of_small_invariant_defect (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := elementary I A) dim Ω Z φ)
    (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i) (hI : 3 ≤ Fintype.card I)
    {base : V} (hb : base ≠ 0) (h : S) (hh : Fixed dim Ω Z φ base h) (b : V)
    (hAB : LinearIndependent (ZMod 2) ![base, b]) (hb₀ : b ≠ 0)
    (hAB₀ : base + b ≠ 0) (hSmall : defect dim Ω Z φ hPres hb h base b ≤ 1 / 100) :
    ∃ r : S, Fixed dim Ω Z φ base r ∧
      hamming dim Ω Z h r ≤ 3 * defect dim Ω Z φ hPres hb h base b ∧
      defect dim Ω Z φ hPres hb r base b = 0 ∧
      ∀ a c : V, orbit dim Ω Z φ hPres hb r a * orbit dim Ω Z φ hPres hb r c =
        orbit dim Ω Z φ hPres hb r (a + c) := by
  let g₁ := k (columnMatrix hb base hb)
  let g₂ := k (columnMatrix hb b hb₀)
  let g₃ := k (columnMatrix hb (base + b) hAB₀)
  let T := invariantSigns dim Ω Z φ hPres (P (line base))
  let ρ := pairDefect dim Ω Z φ hPres g₁ g₂ g₃
  have hEq (x : S) : ρ x = defect dim Ω Z φ hPres hb x base b := by
    unfold ρ pairDefect defect orbit
    rw [dite_eq_right hb, dite_eq_right hb₀, dite_eq_right hAB₀]
  have hT (x : S) : x ∈ T ↔ Fixed dim Ω Z φ base x := by
    change (∀ g ∈ P (line base), conjugateSign dim Ω Z φ hPres g x = x) ↔ _
    exact ⟨fun hx g hg => congrArg Subtype.val (hx g hg),
      fun hx g hg => Subtype.ext (hx g hg)⟩
  have hStep : ∀ x ∈ T, ρ x ≤ 1 / 100 → ∃ y ∈ T,
      hamming dim Ω Z x y ≤ 2 * ρ x ∧ ρ y ≤ SignCorrectionIteration.rate * ρ x := by
    intro x hx hs
    rw [hEq] at hs
    obtain ⟨y, hy, hNear, hContract⟩ := invariant_step dim Ω Z hΩ φ hPres hb x hAngle hErg
      hd hI ((hT x).mp hx) b hAB hb₀ hAB₀ hs
    refine ⟨y, (hT y).mpr hy, ?_, ?_⟩
    · rwa [hEq]
    · rw [hEq, hEq]
      simpa only [SignCorrectionIteration.rate] using hContract
  obtain ⟨r, hr, hZero, hNear⟩ := iterate_invariant_sign dim Ω Z φ hPres hΩ hd
    (P (line base)) g₁ g₂ g₃ hStep h ((hT h).mpr hh) ((hEq h).trans_le hSmall)
  have hrFixed := (hT r).mp hr
  have hZero' : defect dim Ω Z φ hPres hb r base b = 0 := (hEq r).symm.trans hZero
  change hamming dim Ω Z h r ≤ 3 * ρ h at hNear
  rw [hEq] at hNear
  exact ⟨r, hrFixed, hNear, hZero',
    exact_code_of_zero_defect dim Ω Z φ hPres hd hb r hrFixed hAB hZero'⟩

end Papers.LowTotalDegree.BCSHalting.TracialBLRInvariantCode
