module

public import Papers.LowTotalDegree.BCSHalting.TracialBLRProjectedCode
public import Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeDefect
public import Papers.LowTotalDegree.BCSHalting.TracialFiniteCodeLists
import Mathlib.Tactic

/-! All inputs to the finite-list transfer are provided by the exact
tracial rounded maps and the BLR theorem. The analytic input left open
here is the quantitative displacement of the full fixed-column projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConcreteListSpec

open Filter Matrix CenterSignRounding BinaryAdaptedCoordinates BinaryBLRRows BinaryLinearElementary
open BinarySpanAngle CorrectedCodeMatrixAction HilbertSubgroupProjection
open TracialUnitaryQuotient TracialCenterInvariantL2 TracialCenterHamming TracialHilbertAction
open TracialBLRModule TracialBLRProjectedCode TracialBinaryOrbit TracialBinaryRows
open TracialBLRCodeSeparation TracialInvariantSignCorrection CorrectedCodeLinearFamily
open TracialFiniteCodeDefect TracialFiniteCodeLists

variable {I A L : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable [Fintype L] [Nonempty L]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "S" => Signs dim Ω Z
local notation "V" => Columns (I := I)
local notation "e[" i "]" => (Pi.single i (1 : ZMod 2) : V)

variable (φ : elementary I A →* GroupQuotient (Ω : Filter ℕ) dim)
variable (hPres : PreservesSigns dim Ω Z φ) (hCard : 4 ≤ Fintype.card I)
variable (R : Reps dim Ω (L := L) φ)

set_option maxHeartbeats 1800000 in
-- The three transports and the rounded finite maximum are used without replacing the defect.
def listSpec (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hAngle : Angle dim Ω φ)
    (hErg : centerSpace dim Ω Z ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ℕ), 0 < dim i)
    (k : I) (b : V) (hAB : LinearIndependent (ZMod 2) ![e[k], b])
    (hB : b ≠ 0) (hDistinct : e[k] ≠ b) (hSum : e[k] + b ≠ 0)
    (hGen : ∀ s, R.generator s ∈ spanStabilizer (A := A) (line e[k]))
    (hOrbit : R.orbitWord 0 = binaryGL (columnMatrix (basis_ne_zero k) e[k] (basis_ne_zero k)) ∧
      R.orbitWord 1 = binaryGL (columnMatrix (basis_ne_zero k) b hB) ∧
      R.orbitWord 2 = binaryGL (columnMatrix (basis_ne_zero k) (e[k] + b) hSum))
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hProj : ∀ a : S, ‖signVector dim Ω Z a - expectation (tracialIso dim Ω φ)
      (spanStabilizer (A := A) (line e[k])) (signVector dim Ω Z a)‖ ^ 2 ≤ κ * eta Z R hPres a) :
    Spec dim Ω Z (Code dim Ω Z φ hPres hCard) := by
  let K : ℝ := 100 + 301 * κ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRho (a : S) : rho Z R hPres a =
      defect dim Ω Z φ hPres (basis_ne_zero k) a e[k] b := by
    unfold rho pairDefect defect orbit
    rw [hOrbit.1, hOrbit.2.1, hOrbit.2.2, dite_eq_right (basis_ne_zero k),
      dite_eq_right hB, dite_eq_right hSum]
  refine
    { code := signCode dim Ω Z φ hPres hCard k
      defect := coordinateDefect Z R
      limitDefect := delta Z R hPres
      defect_nonneg := coordinateDefect_nonneg Z R
      defect_zero := coordinateDefect_zero Z R
      defect_limit := coordinateDefect_limit Z R hPres
      limitDefect_zero := ?_
      sep := ?_
      K := K
      K_nonneg := hK
      correct := ?_
      cutoff := (1 / 100) / (K + 1)
      cutoff_pos := by positivity
      cutoff_small := ?_ }
  · intro c
    let a := signAt dim Ω Z φ hPres hCard k c
    change eta Z R hPres a + rho Z R hPres a = 0
    have he : eta Z R hPres a = 0 := by
      unfold eta
      have hFix (s : L) : conjugateSign dim Ω Z φ hPres (R.generator s) a = a :=
        Subtype.ext (fixed_signAt dim Ω Z φ hPres hCard k c _ (hGen s))
      have hD : hamming dim Ω Z a a = 0 := by
        rw [TracialCenterHammingMetric.hamming_eq_sq, sub_self, norm_zero]
        norm_num
      simp only [hFix, hD, Finset.sup'_const]
    have hr : rho Z R hPres a = 0 := by
      rw [hRho, defect, orbit_signAt_add]
      rw [TracialCenterHammingMetric.hamming_eq_sq, sub_self, norm_zero]
      norm_num
    rw [he, hr, add_zero]
  · intro x y hxy
    let p := signAt dim Ω Z φ hPres hCard k x
    let q := signAt dim Ω Z φ hPres hCard k y
    have hn : p ≠ q := fun he => hxy (signAt_injective dim Ω Z φ hPres hCard k he)
    have hs := separated_codewords dim Ω Z φ hPres hAngle hErg hd (basis_ne_zero k)
      p q (fixed_signAt dim Ω Z φ hPres hCard k x)
      (fixed_signAt dim Ω Z φ hPres hCard k y) hn hB hDistinct hSum
      (orbit_signAt_add dim Ω Z φ hPres hCard k x e[k] b)
      (orbit_signAt_add dim Ω Z φ hPres hCard k y e[k] b)
    change _ ≤ hamming dim Ω Z p q
    linarith only [(abs_le.mp hs).1]
  · intro a
    obtain ⟨c, hc⟩ := projected_correction dim Ω Z hΩ φ hPres hAngle hErg hd
      hCard k b hAB hB hSum a
    have h1 := hProj a
    rw [← hRho] at hc
    refine ⟨c, hc.trans ?_⟩
    change _ ≤ K * (eta Z R hPres a + rho Z R hPres a)
    have h2 := eta_nonneg Z R hPres a
    have h3 := rho_nonneg Z R hPres a
    dsimp only [K]
    nlinarith only [h1, h2, h3, mul_nonneg hκ h3]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < K + 1)).mpr
    linarith

end Papers.LowTotalDegree.BCSHalting.TracialConcreteListSpec
