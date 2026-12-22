module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterPlaneMargin
public import Papers.LowTotalDegree.BCSHalting.TracialWeakMaskCovariance
public import Papers.LowTotalDegree.BCSHalting.TracialConditionalGood
import Mathlib.Tactic

/-! The canonical corrected sign and both spectral exceptions inherit
the fixedness of their conditional means. In particular a line mean
fixed by the larger line stabilizer gives a fixed sign and good mask
under the output-plane subgroup. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConditionalGoodFixed

open Filter UniformSpace CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialCenterInvariantL2
open TracialCenterSpectralCovariance TracialCenterCanonicalSign TracialCenterPlaneMargin
open TracialCenterWeakMask TracialPositiveSpectralLimit TracialCenterMarginEvent
open TracialWeakMaskCovariance TracialConditionalGood
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

local notation "el" => signElement dim Ω Z
local notation "act" => exactAction dim (Ω : Filter ℕ) φ

theorem canonical_fixed (hPres : PreservesSigns dim Ω Z φ) (s : G)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1)
    (hF : act s (q dim Ω (ofCoefficients dim Z f hf)) = q dim Ω (ofCoefficients dim Z f hf)) :
    act s (el (canonicalSign dim Ω Z hΩ f)) = el (canonicalSign dim Ω Z hΩ f) := by
  rw [signElement_conj dim Ω Z φ s _ hPres]
  exact congrArg (el) (Subtype.ext (canonical_conjugate dim Ω Z hΩ φ hPres s f f hf hf hF))

theorem positive_cut_fixed (hPres : PreservesSigns dim Ω Z φ) (s : G)
    (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1)
    (hF : act s (q dim Ω (ofCoefficients dim Z f hf)) = q dim Ω (ofCoefficients dim Z f hf)) :
    act s (positiveCut dim Ω Z hΩ f) = positiveCut dim Ω Z hΩ f := by
  unfold positiveCut positiveEvent
  rw [action_smul, (act s).map_add, (act s).map_one, canonical_fixed dim Ω Z hΩ φ hPres s f hf hF]

theorem half_difference_class (f g : ∀ i, J i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1) :
    q dim Ω (ofCoefficients dim Z (halfDifference f g) (halfDifference_bounded f g hf hg)) =
      (1 / 2 : ℂ) •
        (q dim Ω (ofCoefficients dim Z f hf) - q dim Ω (ofCoefficients dim Z g hg)) := by
  apply Completion.coe_injective (E dim Ω)
  change dense dim Ω _ = coeL2 dim Ω ((1 / 2 : ℂ) • (_ - _))
  have hSub (X Y : E dim Ω) :
      coeL2 dim Ω (X - Y) = coeL2 dim Ω X - coeL2 dim Ω Y := Completion.coe_sub X Y
  rw [TracialConditionalExpectation.coeL2_smul, hSub]
  exact dense_half_difference dim Ω Z f g hf hg

set_option maxHeartbeats 900000 in
-- Resolve the actual bounded quotient and the two coefficient representatives.
theorem margin_event_fixed (hPres : PreservesSigns dim Ω Z φ) (s : G)
    (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1)
    (hF : act s (q dim Ω (ofCoefficients dim Z f hf)) = q dim Ω (ofCoefficients dim Z f hf))
    (hG : act s (q dim Ω (ofCoefficients dim Z g hg)) = q dim Ω (ofCoefficients dim Z g hg)) :
    act s (marginEvent dim Ω Z hΩ (halfDifference f g) (1 / 20)) =
      marginEvent dim Ω Z hΩ (halfDifference f g) (1 / 20) := by
  let v := halfDifference f g
  let w (x : ℝ) := |x| - 1 / 20
  have hv := halfDifference_bounded f g hf hg
  have hW (x : ℝ) (hx : |x| ≤ 1) : |w x| ≤ 1 := by
    apply abs_le.mpr
    unfold w
    constructor <;> linarith only [hx, abs_nonneg x]
  have hL (x y : ℝ) : |w x - w y| ≤ 1 * |x - y| := by
    unfold w
    rw [show |x| - 1 / 20 - (|y| - 1 / 20) = |x| - |y| by ring, one_mul]
    exact abs_abs_sub_abs_le_abs_sub x y
  have hV : act s (q dim Ω (ofCoefficients dim Z v hv)) =
      q dim Ω (ofCoefficients dim Z v hv) := by
    change act s (q dim Ω (ofCoefficients dim Z (halfDifference f g) hv)) =
      q dim Ω (ofCoefficients dim Z (halfDifference f g) hv)
    rw [half_difference_class dim Ω Z f g hf hg, action_smul,
      (act s).map_sub, hF, hG]
  have hCut := transform_covariant dim Ω Z φ s v v hv hv w hW 1 (by norm_num) hL hV
  change act s (positiveCut dim Ω Z hΩ (fun i => w ∘ v i)) =
    positiveCut dim Ω Z hΩ (fun i => w ∘ v i)
  exact positive_cut_fixed dim Ω Z hΩ φ hPres s (fun i => w ∘ v i) _ hCut

theorem good_event_fixed (hPres : PreservesSigns dim Ω Z φ) (s : G)
    (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hg : ∀ i j, |g i j| ≤ 1)
    (hF : act s (q dim Ω (ofCoefficients dim Z f hf)) = q dim Ω (ofCoefficients dim Z f hf))
    (hG : act s (q dim Ω (ofCoefficients dim Z g hg)) = q dim Ω (ofCoefficients dim Z g hg)) :
    act s (goodEvent dim Ω Z hΩ f g) = goodEvent dim Ω Z hΩ f g := by
  unfold goodEvent
  rw [(act s).map_mul, (act s).map_sub, (act s).map_sub, (act s).map_one,
    weak_event_conj dim Ω Z hΩ φ hPres s f f hf hf hF,
    margin_event_fixed dim Ω Z hΩ φ hPres s f g hf hg hF hG]

end Papers.LowTotalDegree.BCSHalting.TracialConditionalGoodFixed
