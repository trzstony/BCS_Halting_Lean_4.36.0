module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterPositiveAlgebra
public import Papers.LowTotalDegree.BCSHalting.TracialWeakBoundAssembly
public import Papers.LowTotalDegree.BCSHalting.TracialExpectationBimodule
import Mathlib.Tactic

/-! Conditional disagreement is at most one tenth of any fixed mask
contained in the two good spectral sets. This uses the exact trace
pairing of the subgroup expectation and the genuine good-mask
correlation bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConditionalDisagreement

open Filter UniformSpace CenterSignRounding TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialDenseBounds TracialSignIndicators TracialCenterInvariantL2
open TracialCenterCodeSeparation TracialCenterMeanCoefficients TracialCenterSpectralCovariance
open TracialCenterCanonicalSign TracialConditionalGood TracialCenterPositiveAlgebra
open TracialWeakBoundAssembly
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

local notation "el" => signElement dim Ω Z

theorem coeff_commute_sign (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (a : Signs dim Ω Z) :
    Commute (q dim Ω (ofCoefficients dim Z f hf)) (el a) := by
  obtain ⟨Y, _, hLocal, hEq⟩ := sign_in_box dim Ω Z a
  choose g hg hY using hLocal
  have hRep : ofCoefficients dim Z g hg = Y := by
    apply Subtype.ext
    funext i
    exact (hY i).symm
  have hYe : q dim Ω Y = el a := Completion.coe_injective (E dim Ω) hEq
  rw [← hYe, ← hRep]
  exact coefficients_commute dim Ω Z f g hf hg

theorem masked_negative_mass (T x : E dim Ω) :
    joint dim Ω T (negative dim Ω x) = (mass dim Ω T - mass dim Ω (T * x)) / 2 := by
  unfold joint negative mass
  rw [mul_smul_comm, TracialHilbertCore.trace_smul, mul_sub, mul_one]
  have hSub :
      TracialLimitFunctional.traceFun dim Ω (T - T * x) =
        TracialLimitFunctional.traceFun dim Ω T - TracialLimitFunctional.traceFun dim Ω (T * x) :=
    (TracialHilbertCore.traceLinear dim Ω).map_sub T (T * x)
  have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hSub, hHalf, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

set_option maxHeartbeats 1000000 in
-- Expose the exact real trace pairing in the actual bounded quotient.
theorem conditional_disagreement_on_good
    (hΩ : (Ω : Filter ℕ) ≤ atTop) (P : Subgroup G)
    (a : Signs dim Ω Z) (f g : ∀ i, J i → ℝ) (hg : ∀ i j, |g i j| ≤ 1)
    (hMean : TracialConditionalExpectation.expectation dim Ω hΩ (φ.comp P.subtype) (el a) =
      q dim Ω (ofCoefficients dim Z g hg))
    {K T : E dim Ω} (hK : PositiveBox dim Ω Z K)
    (hT : T = K * goodEvent dim Ω Z hΩ f g)
    (hTFixed : ∀ s ∈ P, exactAction dim (Ω : Filter ℕ) φ s T = T)
    (hSignFixed : ∀ s ∈ P, exactAction dim (Ω : Filter ℕ) φ s
      (el (canonicalSign dim Ω Z hΩ f)) = el (canonicalSign dim Ω Z hΩ f)) :
    joint dim Ω T (negative dim Ω (el (a * canonicalSign dim Ω Z hΩ f))) ≤
      (1 / 10 : ℝ) * mass dim Ω T := by
  let r := canonicalSign dim Ω Z hΩ f
  let N := q dim Ω (ofCoefficients dim Z g hg)
  have hTpos : PositiveBox dim Ω Z T :=
    hT.symm ▸ pos_mul dim Ω Z hK (pos_goodEvent dim Ω Z hΩ f g)
  have hTR : star (T * el r) = T * el r := by
    rw [star_mul, signElement_star, pos_star dim Ω Z hTpos, (pos_commute_sign dim Ω Z hTpos r).eq]
  have hInv (s : P) :
      exactAction dim (Ω : Filter ℕ) (φ.comp P.subtype) s (T * el r) = T * el r := by
    change exactAction dim (Ω : Filter ℕ) φ s.val (T * el r) = _
    rw [(exactAction dim (Ω : Filter ℕ) φ s.val).map_mul,
      hTFixed s.val s.property, hSignFixed s.val s.property]
  have hPair := TracialConditionalExpectation.expectation_pairing dim Ω hΩ
    (φ.comp P.subtype) (el a) (T * el r) hInv
  rw [hTR, hMean] at hPair
  have hTrace : mass dim Ω (T * el r * N) = mass dim Ω (T * el r * el a) :=
    congrArg Complex.re hPair
  have hCorr := good_correlation_box dim Ω Z hΩ f g hg hK
  rw [← hT, mul_assoc T, (coeff_commute_sign dim Ω Z g hg r).eq, ← mul_assoc T] at hCorr
  change (8 / 10 : ℝ) * mass dim Ω T ≤ mass dim Ω (T * el r * N) at hCorr
  rw [hTrace, mul_assoc T, (sign_commute dim Ω Z r a).eq, ← signElement_mul] at hCorr
  rw [masked_negative_mass]
  linarith

end Papers.LowTotalDegree.BCSHalting.TracialConditionalDisagreement
