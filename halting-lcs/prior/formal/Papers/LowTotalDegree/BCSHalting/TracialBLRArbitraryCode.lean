module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRInvariantCode
public import Papers.LowTotalDegree.BCSHalting.TracialPOneSignCorrection
import Mathlib.Tactic

/-! The full arbitrary-sign correction on the actual tracial-center signs
and actual finite generating alphabet. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBLRArbitraryCode

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows BinaryLinearElementary
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterHamming TracialHilbertAction
open TracialBinaryOrbit TracialBinaryCode TracialBinaryRows TracialBLRInvariantCode
open TracialPOneSignRounding TracialPOneSignCorrection TracialInvariantSignCorrection
open BinaryCoordinateStabilizer EJPOneProjection EJPrecisionBounds MatrixSOSKazhdanInputs
open HilbertSubgroupProjection CorrectedCodeMatrixAction MatrixMachineWitness

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z
local notation "base[" n "]" => (Pi.single (0 : Fin (n + 4)) (1 : ZMod 2) : Fin (n + 4) → ZMod 2)

set_option maxHeartbeats 1800000 in
-- Join the exact invariant code recovery to the actual P₁ Kazhdan bridge.
theorem correction_actual (hΩ : (Ω : Filter ℕ) ≤ atTop) (n : ℕ)
    (φ : CoordGroup n →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns (G := CoordGroup n) dim Ω Z φ)
    (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hBase : base[n] ≠ 0) (b : Fin (n + 4) → ZMod 2)
    (hAB : LinearIndependent (ZMod 2) ![base[n], b]) (hB : b ≠ 0) (hSum : base[n] + b ≠ 0)
    (a : S) {η : ℝ}
    (hη : ∀ s : POneLetter (n + 1),
      hamming dim Ω Z (conjugateSign dim Ω Z φ hPres (columnGenerator n s).val a) a ≤ η)
    (hη₀ : 0 ≤ η) :
    ∃ r : S, Fixed dim Ω Z φ base[n] r ∧
      hamming dim Ω Z a r ≤
        100 * defect dim Ω Z φ hPres hBase a base[n] b + 1204 * (pOneFactor n : ℝ) ^ 2 * η ∧
      ∀ v w : Fin (n + 4) → ZMod 2,
        orbit dim Ω Z φ hPres hBase r v * orbit dim Ω Z φ hPres hBase r w =
          orbit dim Ω Z φ hPres hBase r (v + w) := by
  let g₁ := binaryGL (A := A) (columnMatrix hBase (base[n]) hBase)
  let g₂ := binaryGL (A := A) (columnMatrix hBase b hB)
  let g₃ := binaryGL (A := A) (columnMatrix hBase (base[n] + b) hSum)
  let T := invariantSigns dim Ω Z φ hPres (ColumnZero n)
  let ρ := pairDefect dim Ω Z φ hPres g₁ g₂ g₃
  have hRho (x : S) : ρ x = defect dim Ω Z φ hPres hBase x base[n] b := by
    unfold ρ pairDefect defect orbit
    rw [dite_eq_right hBase, dite_eq_right hB, dite_eq_right hSum]
  have hF : BinarySpanAngle.spanStabilizer (A := A) (line (base[n])) = ColumnZero n :=
    line_fixColumn 0
  have hT (x : S) : x ∈ T ↔ Fixed dim Ω Z φ base[n] x := by
    unfold Fixed
    rw [hF]
    change (∀ g ∈ ColumnZero n, conjugateSign dim Ω Z φ hPres g x = x) ↔ _
    exact ⟨fun hx g hg => congrArg Subtype.val (hx g hg),
      fun hx g hg => Subtype.ext (hx g hg)⟩
  have hI : 3 ≤ Fintype.card (Fin (n + 4)) := by simp only [Fintype.card_fin]; omega
  have hSmall : ∀ x ∈ T, ρ x ≤ 1 / 100 → ∃ y ∈ T, ρ y = 0 ∧
      hamming dim Ω Z x y ≤ 3 * ρ x := by
    intro x hx hs
    rw [hRho] at hs
    obtain ⟨y, hy, hNear, hZero, _⟩ :=
      correction_of_small_invariant_defect dim Ω Z hΩ φ hPres hAngle hErg hd hI hBase
        x ((hT x).mp hx) b hAB hB hSum hs
    exact ⟨y, (hT y).mpr hy, (hRho y).trans hZero, by rwa [hRho]⟩
  obtain ⟨r, hr, hZero, hNear⟩ :=
    actual_arbitrary_correction dim Ω Z hΩ n φ hPres g₁ g₂ g₃ hd hSmall a hη hη₀
  have hrFix := (hT r).mp hr
  have hZero' : defect dim Ω Z φ hPres hBase r base[n] b = 0 := (hRho r).symm.trans hZero
  change hamming dim Ω Z a r ≤ 100 * ρ a + _ at hNear
  rw [hRho] at hNear
  exact ⟨r, hrFix, hNear, exact_code_of_zero_defect dim Ω Z φ hPres hd hBase r hrFix hAB hZero'⟩

end Papers.LowTotalDegree.BCSHalting.TracialBLRArbitraryCode
