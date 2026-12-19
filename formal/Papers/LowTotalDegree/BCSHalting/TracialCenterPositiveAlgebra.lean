module

public import Papers.LowTotalDegree.BCSHalting.TracialConditionalGood
public import Papers.LowTotalDegree.BCSHalting.TracialCenterHamming
import Mathlib.Tactic

/-! A small positive-coordinate algebra for internal center events.
Canonical cuts and sign events have nonnegative coefficient
representatives, and the class is closed under products and the
complement. This keeps mask arguments in the actual tracial quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterPositiveAlgebra

open Filter UniformSpace CenterSignRounding CenterCoefficientBall TracialMatrixQuotient
open TracialHilbertAction TracialDenseBounds TracialSignIndicators TracialCenterInvariantL2
open TracialCenterCodeSeparation TracialCenterHamming TracialCenterSpectralCovariance
open TracialCenterWeakMask TracialCenterMeanCoefficients TracialCenterCanonicalSign
open TracialPositiveSpectralLimit TracialCenterMarginEvent TracialConditionalGood

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def PositiveBox (X : E dim Ω) : Prop :=
  ∃ (f : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1), (∀ i j, 0 ≤ f i j) ∧
    q dim Ω (ofCoefficients dim Z f hf) = X

theorem pos_one : PositiveBox dim Ω Z 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => by norm_num, fun _ _ => by norm_num, ?_⟩
  rw [← (q dim Ω).map_one]
  congr 1
  apply Subtype.ext
  funext i
  exact form_one (Z i)

theorem pos_mul {X Y : E dim Ω} (hX : PositiveBox dim Ω Z X) (hY : PositiveBox dim Ω Z Y) :
    PositiveBox dim Ω Z (X * Y) := by
  obtain ⟨f, hf, hf₀, rfl⟩ := hX
  obtain ⟨g, hg, hg₀, rfl⟩ := hY
  refine ⟨fun i j => f i j * g i j, fun i j => ?_, fun i j => mul_nonneg (hf₀ i j) (hg₀ i j), ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf i j) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hg i j)
  · rw [← (q dim Ω).map_mul]
    congr 1
    apply Subtype.ext
    funext i
    exact (form_mul (Z i) (f i) (g i)).symm

theorem pos_compl {X : E dim Ω} (hX : PositiveBox dim Ω Z X) : PositiveBox dim Ω Z (1 - X) := by
  obtain ⟨f, hf, hf₀, rfl⟩ := hX
  have h₀ (i j) : 0 ≤ 1 - f i j := sub_nonneg.mpr (abs_le.mp (hf i j)).2
  refine ⟨fun i j => 1 - f i j, fun i j => ?_, h₀, ?_⟩
  · exact abs_le.mpr ⟨by linarith only [h₀ i j], by linarith only [hf₀ i j]⟩
  · rw [← (q dim Ω).map_one, ← (q dim Ω).map_sub]
    congr 1
    apply Subtype.ext
    funext i
    change form (Z i) (fun j => 1 - f i j) = 1 - form (Z i) (f i)
    rw [← form_one (Z i), form_sub]

theorem positive_sign_box (a : Signs dim Ω Z) :
    PositiveBox dim Ω Z (positiveEvent dim Ω (signElement dim Ω Z a)) := by
  obtain ⟨Y, _, hLoc, hY⟩ := sign_in_box dim Ω Z a
  choose f hf hRep using hLoc
  let g : ∀ i, J i → ℝ := fun i j => (1 + f i j) / 2
  have hg₀ (i j) : 0 ≤ g i j := by
    have h := (abs_le.mp (hf i j)).1
    unfold g
    linarith
  have hg (i j) : |g i j| ≤ 1 := by
    have h := (abs_le.mp (hf i j)).2
    apply abs_le.mpr
    unfold g at *
    constructor <;> linarith only [h, hg₀ i j]
  refine ⟨g, hg, hg₀, ?_⟩
  have hSeq : ofCoefficients dim Z g hg = (1 / 2 : ℂ) • (1 + Y) := by
    apply Subtype.ext
    funext i
    change form (Z i) (g i) = (1 / 2 : ℂ) • (1 + Y.val i)
    rw [hRep i]
    have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hHalf, ← form_one (Z i), ← form_add, ← form_smul]
    congr 1
    funext j
    unfold g
    ring
  apply UniformSpace.Completion.coe_injective (E dim Ω)
  change dense dim Ω (ofCoefficients dim Z g hg) =
    coeL2 dim Ω (positiveEvent dim Ω (signElement dim Ω Z a))
  rw [hSeq, dense_affine, hY]
  unfold positiveEvent signVector
  rw [TracialConditionalExpectation.coeL2_smul, TracialConditionalExpectation.coeL2_add]

theorem pos_goodEvent (hΩ : (Ω : Filter ℕ) ≤ atTop) (f g : ∀ i, J i → ℝ) :
    PositiveBox dim Ω Z (goodEvent dim Ω Z hΩ f g) :=
  pos_mul dim Ω Z (pos_compl dim Ω Z (positive_sign_box dim Ω Z _))
    (pos_compl dim Ω Z (positive_sign_box dim Ω Z _))

theorem good_correlation_box (hΩ : (Ω : Filter ℕ) ≤ atTop) (f g : ∀ i, J i → ℝ)
    (hg : ∀ i j, |g i j| ≤ 1) {X : E dim Ω} (hX : PositiveBox dim Ω Z X) :
    (8 / 10 : ℝ) * mass dim Ω (X * goodEvent dim Ω Z hΩ f g) ≤
      mass dim Ω (X * goodEvent dim Ω Z hΩ f g * q dim Ω (ofCoefficients dim Z g hg) *
        signElement dim Ω Z (canonicalSign dim Ω Z hΩ f)) := by
  obtain ⟨h, hh, hh₀, rfl⟩ := hX
  exact mask_correlation dim Ω Z hΩ f g h hg hh hh₀

theorem coefficients_commute (f g : ∀ i, J i → ℝ) (hf : ∀ i j, |f i j| ≤ 1)
    (hg : ∀ i j, |g i j| ≤ 1) :
    Commute (q dim Ω (ofCoefficients dim Z f hf)) (q dim Ω (ofCoefficients dim Z g hg)) := by
  change q dim Ω (ofCoefficients dim Z f hf) * q dim Ω (ofCoefficients dim Z g hg) =
    q dim Ω (ofCoefficients dim Z g hg) * q dim Ω (ofCoefficients dim Z f hf)
  rw [← (q dim Ω).map_mul, ← (q dim Ω).map_mul]
  congr 1
  apply Subtype.ext
  funext i
  change form (Z i) (f i) * form (Z i) (g i) = form (Z i) (g i) * form (Z i) (f i)
  rw [form_mul, form_mul]
  congr 1
  funext j
  ring

theorem pos_commute {X Y : E dim Ω} (hX : PositiveBox dim Ω Z X) (hY : PositiveBox dim Ω Z Y) :
    Commute X Y := by
  obtain ⟨f, hf, _, rfl⟩ := hX
  obtain ⟨g, hg, _, rfl⟩ := hY
  exact coefficients_commute dim Ω Z f g hf hg

theorem pos_star {X : E dim Ω} (hX : PositiveBox dim Ω Z X) : star X = X := by
  obtain ⟨f, hf, _, rfl⟩ := hX
  rw [TracialQuotientStar.star_q]
  congr 1
  apply Subtype.ext
  funext i
  exact (form_hermitian (Z i) (f i)).eq

theorem pos_commute_sign {X : E dim Ω} (hX : PositiveBox dim Ω Z X) (a : Signs dim Ω Z) :
    Commute X (signElement dim Ω Z a) := by
  obtain ⟨Y, _, hLocal, hEq⟩ := sign_in_box dim Ω Z a
  choose g hg hY using hLocal
  have hRep : ofCoefficients dim Z g hg = Y := by
    apply Subtype.ext
    funext i
    exact (hY i).symm
  have hYe : q dim Ω Y = signElement dim Ω Z a := Completion.coe_injective (E dim Ω) hEq
  obtain ⟨f, hf, _, rfl⟩ := hX
  rw [← hYe, ← hRep]
  exact coefficients_commute dim Ω Z f g hf hg

theorem negative_sign_box (a : Signs dim Ω Z) :
    PositiveBox dim Ω Z (negative dim Ω (signElement dim Ω Z a)) := by
  have hEq : negative dim Ω (signElement dim Ω Z a) =
      1 - positiveEvent dim Ω (signElement dim Ω Z a) := by
    unfold negative positiveEvent
    rw [smul_add, smul_sub]
    have hHalf : (1 / 2 : ℂ) • (1 : E dim Ω) + (1 / 2 : ℂ) • (1 : E dim Ω) = 1 := by
      rw [← add_smul, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, one_smul]
    have hHalf' : (1 : E dim Ω) - (1 / 2 : ℂ) • 1 = (1 / 2 : ℂ) • 1 :=
      sub_eq_iff_eq_add.mpr hHalf.symm
    symm
    calc
      _ = ((1 : E dim Ω) - (1 / 2 : ℂ) • 1) - (1 / 2 : ℂ) • signElement dim Ω Z a := by
        abel
      _ = _ := by rw [hHalf']
  rw [hEq]
  exact pos_compl dim Ω Z (positive_sign_box dim Ω Z a)


end Papers.LowTotalDegree.BCSHalting.TracialCenterPositiveAlgebra
