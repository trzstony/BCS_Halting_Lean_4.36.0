module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRModule
public import Papers.LowTotalDegree.BCSHalting.TracialBLRInvariantCode
public import Papers.LowTotalDegree.BCSHalting.TracialArbitrarySignCorrection
import Mathlib.Tactic

/-! Separate the generic BLR theorem over the gate-germ coefficient
ring from the analytic input controlling its fixed-column projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBLRProjectedCode

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows
open BinaryLinearElementary BinarySpanAngle CorrectedCodeMatrixAction
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterHamming TracialHilbertAction
open TracialBinaryOrbit TracialBinaryCode TracialBinaryRows TracialBLRInvariantCode
open TracialBLRModule TracialInvariantSignCorrection TracialArbitrarySignCorrection
open HilbertSubgroupProjection

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z
local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)

set_option maxHeartbeats 1800000 in
-- Apply the exact BLR iteration to the projection for the full germ-ring column subgroup.
theorem projected_correction (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
    (hPres : PreservesSigns dim Ω Z φ)
    (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (hCard : 4 ≤ Fintype.card I) (k : I) (b : V)
    (hAB : LinearIndependent (ZMod 2) ![e[k], b]) (hB : b ≠ 0) (hSum : e[k] + b ≠ 0)
    (a : S) :
    ∃ c : Code dim Ω Z φ hPres hCard,
      hamming dim Ω Z a (signAt dim Ω Z φ hPres hCard k c) ≤
        100 * defect dim Ω Z φ hPres (basis_ne_zero k) a e[k] b +
        301 * ‖signVector dim Ω Z a - expectation (tracialIso dim Ω φ)
          (spanStabilizer (A := A) (line e[k])) (signVector dim Ω Z a)‖ ^ 2 := by
  let hb := basis_ne_zero k
  let P := spanStabilizer (A := A) (line e[k])
  let g₁ := binaryGL (A := A) (columnMatrix hb e[k] hb)
  let g₂ := binaryGL (A := A) (columnMatrix hb b hB)
  let g₃ := binaryGL (A := A) (columnMatrix hb (e[k] + b) hSum)
  let T := invariantSigns dim Ω Z φ hPres P
  let ρ := pairDefect dim Ω Z φ hPres g₁ g₂ g₃
  have hRho (x : S) : ρ x = defect dim Ω Z φ hPres hb x e[k] b := by
    unfold ρ pairDefect defect orbit
    rw [dite_eq_right hb, dite_eq_right hB, dite_eq_right hSum]
  have hT (x : S) : x ∈ T ↔ Fixed dim Ω Z φ e[k] x := by
    exact ⟨fun hx g hg => congrArg Subtype.val (hx g hg),
      fun hx g hg => Subtype.ext (hx g hg)⟩
  have hSmall : ∀ x ∈ T, ρ x ≤ 1 / 100 → ∃ y ∈ T, ρ y = 0 ∧
      hamming dim Ω Z x y ≤ 3 * ρ x := by
    intro x hx hs
    rw [hRho] at hs
    obtain ⟨y, hy, hNear, hZero, _⟩ :=
      correction_of_small_invariant_defect dim Ω Z hΩ φ hPres hAngle hErg hd
        (by omega) hb x ((hT x).mp hx) b hAB hB hSum hs
    exact ⟨y, (hT y).mpr hy, (hRho y).trans hZero, by rwa [hRho]⟩
  obtain ⟨r, hr, hZero, hNear⟩ :=
    reduce_arbitrary_correction dim Ω Z hΩ φ hd hPres P g₁ g₂ g₃ hSmall a
  have hFix := (hT r).mp hr
  have hAdd := exact_code_of_zero_defect dim Ω Z φ hPres hd hb r hFix hAB
    ((hRho r).symm.trans hZero)
  let c := codeOfSign dim Ω Z φ hPres hCard k r hFix hAdd
  refine ⟨c, ?_⟩
  change hamming dim Ω Z a r ≤ 100 * ρ a + _ at hNear
  rw [hRho] at hNear
  rw [signAt_codeOfSign]
  exact hNear

end Papers.LowTotalDegree.BCSHalting.TracialBLRProjectedCode
