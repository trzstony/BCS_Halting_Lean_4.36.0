module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterWeakMask
public import Papers.LowTotalDegree.BCSHalting.TracialExpectationBimodule
import Mathlib.Tactic

/-! The actual weak-mean event is fixed wherever its conditional mean
is fixed. Masking predictions then commutes with the line-span
conditional expectation, as required for the weak-set correlation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialWeakMaskCovariance

open Filter CenterSignRounding CenterWeakMask TracialMatrixQuotient TracialQuotientAction
open TracialHilbertAction TracialCenterInvariantL2 TracialCenterSpectralCovariance
open TracialCenterCanonicalSign TracialCenterWeakMask TracialCenterMeanCoefficients
open HilbertSubgroupProjection
open TracialUnitaryQuotient (GroupQuotient)

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))
variable (hΩ : (Ω : Filter ℕ) ≤ atTop)
variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

theorem action_smul (g : G) (c : ℂ) (x : E dim Ω) :
    exactAction dim (Ω : Filter ℕ) φ g (c • x) =
      c • exactAction dim (Ω : Filter ℕ) φ g x := by
  rw [exactAction_apply, exactAction_apply, mul_smul_comm, smul_mul_assoc]

set_option synthInstance.maxHeartbeats 150000 in
-- Resolve the bounded quotient algebra and its exact automorphism.
theorem weak_event_conj (hPres : PreservesSigns dim Ω Z φ) (g : G)
    (f h : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1)
    (hEq : exactAction dim (Ω : Filter ℕ) φ g (q dim Ω (ofCoefficients dim Z f hf)) =
      q dim Ω (ofCoefficients dim Z h hh)) :
    exactAction dim (Ω : Filter ℕ) φ g (weakEvent dim Ω Z hΩ f) =
      weakEvent dim Ω Z hΩ h := by
  let f' : ∀ i, J i → ℝ := fun i j => weakTransform (f i j)
  let h' : ∀ i, J i → ℝ := fun i j => weakTransform (h i j)
  have hf' (i j) : |f' i j| ≤ 1 := weakTransform_bound (hf i j)
  have hh' (i j) : |h' i j| ≤ 1 := weakTransform_bound (hh i j)
  have hCut := transform_covariant dim Ω Z φ g f h hf hh weakTransform
    (fun _ hx => weakTransform_bound hx) 1 (by norm_num) weakTransform_lipschitz hEq
  have hConj := canonical_conjugate dim Ω Z hΩ φ hPres g f' h' hf' hh' hCut
  have hSig :
      (⟨φ g * (canonicalSign dim Ω Z hΩ f').val * (φ g)⁻¹,
        hPres g _ (canonicalSign dim Ω Z hΩ f').property⟩ : Signs dim Ω Z) =
        canonicalSign dim Ω Z hΩ h' := Subtype.ext hConj
  unfold weakEvent positiveEvent
  rw [action_smul, (exactAction dim (Ω : Filter ℕ) φ g).map_add,
    (exactAction dim (Ω : Filter ℕ) φ g).map_one, signElement_conj dim Ω Z φ g _ hPres]
  exact congrArg (fun c : Signs dim Ω Z => (1 / 2 : ℂ) • (1 + signElement dim Ω Z c)) hSig

theorem masked_conditional_expectation (P : Subgroup G)
    (a e m : E dim Ω) (he : ∀ g ∈ P, exactAction dim (Ω : Filter ℕ) φ g e = e)
    (hm : TracialConditionalExpectation.expectation dim Ω hΩ (φ.comp P.subtype) a = m) :
    expectation (tracialIso dim Ω φ) P (coeL2 dim Ω (e * a)) = coeL2 dim Ω (e * m) := by
  rw [← subgroup_projection_eq dim Ω φ P]
  change TracialL2Projection.projectValue dim Ω (φ.comp P.subtype) (coeL2 dim Ω (e * a)) =
    coeL2 dim Ω (e * m)
  rw [← TracialConditionalExpectation.coe_expectation dim Ω hΩ (φ.comp P.subtype),
    TracialExpectationBimodule.expectation_mul_left dim Ω hΩ (φ.comp P.subtype) a e,
    hm]
  exact fun g => he g.val g.property

end Papers.LowTotalDegree.BCSHalting.TracialWeakMaskCovariance
