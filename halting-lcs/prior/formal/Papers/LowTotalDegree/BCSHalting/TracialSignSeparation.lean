module

public import Papers.LowTotalDegree.BCSHalting.TracialSignIndicators
public import Papers.LowTotalDegree.BCSHalting.TracialSpanAngle
public import Papers.LowTotalDegree.BCSHalting.BinarySpanStabilizers
import Mathlib.Tactic

/-! The covariance of actual tracial sign indicators, and §7 Step 2
separation from the angle and ergodicity. All masses are exact limiting
traces, with no finite-dimensional substitute for conditional means. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSignSeparation

open Filter TracialHilbertAction TracialLimitFunctional TracialSignIndicators
open SignCovarianceBounds
open scoped InnerProductSpace

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)
variable (P Q D : Submodule ℂ (L2 dim Ω))
variable [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [D.HasOrthogonalProjection]

theorem project_mean {e : E dim Ω} (he : IsEvent dim Ω e)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    (hD : D = ℂ ∙ coeL2 dim Ω 1) :
    D.starProjection (coeL2 dim Ω e) = (mass dim Ω e : ℂ) • coeL2 dim Ω 1 := by
  subst D
  rw [Submodule.starProjection_unit_singleton ℂ (unit_norm dim Ω hd),
    inner_one, trace_eq_mass dim Ω he]

theorem event_covariance_le {e f : E dim Ω}
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    (he : IsEvent dim Ω e) (hf : IsEvent dim Ω f) (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hMeanE : D.starProjection (coeL2 dim Ω e) = (mass dim Ω e : ℂ) • coeL2 dim Ω 1)
    (hMeanF : D.starProjection (coeL2 dim Ω f) = (mass dim Ω f : ℂ) • coeL2 dim Ω 1)
    (hP : coeL2 dim Ω e ∈ P) (hQ : coeL2 dim Ω f ∈ Q) {θ : ℝ}
    (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ) :
    |joint dim Ω e f - mass dim Ω e * mass dim Ω f| ≤
      θ * Real.sqrt (mass dim Ω e * (1 - mass dim Ω e)) *
        Real.sqrt (mass dim Ω f * (1 - mass dim Ω f)) := by
  have hc := centered_covariance_le P Q D hDP hDQ hAngle hP hQ
  rw [hMeanE, hMeanF] at hc
  have hPair : ⟪(mass dim Ω e : ℂ) • coeL2 dim Ω 1,
      (mass dim Ω f : ℂ) • coeL2 dim Ω 1⟫_ℂ =
      ((mass dim Ω e * mass dim Ω f : ℝ) : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_one, trace_one dim Ω hd, mul_one]
    simp
  rw [hPair, inner_lift, he.1] at hc
  have hNorm (g : E dim Ω) (hg : IsEvent dim Ω g) :
      ‖coeL2 dim Ω g - (mass dim Ω g : ℂ) • coeL2 dim Ω 1‖ =
        Real.sqrt (mass dim Ω g * (1 - mass dim Ω g)) := by
    rw [← variance_eq dim Ω hg hd, Real.sqrt_sq (norm_nonneg _)]
  rw [hNorm e he, hNorm f hf] at hc
  refine le_trans ?_ hc
  simpa only [Complex.sub_re, Complex.ofReal_re, joint, mass] using
    Complex.abs_re_le_norm (traceFun dim Ω (e * f) -
      ((mass dim Ω e * mass dim Ω f : ℝ) : ℂ))

/-- The two independent columns and their sum have the same sign mass.
When their conditional covariance uses the ergodic common expectation,
the mass of the negative set of a nontrivial codeword is within θ of 1/2. -/
theorem exact_sign_separation {a b : E dim Ω}
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    (ha : star a = a) (ha2 : a * a = 1) (hb : star b = b) (hb2 : b * b = 1)
    (hne : a ≠ 1)
    (hDP : D ≤ P) (hDQ : D ≤ Q)
    (hMeanA : D.starProjection (coeL2 dim Ω (negative dim Ω a)) =
      (mass dim Ω (negative dim Ω a) : ℂ) • coeL2 dim Ω 1)
    (hMeanB : D.starProjection (coeL2 dim Ω (negative dim Ω b)) =
      (mass dim Ω (negative dim Ω b) : ℂ) • coeL2 dim Ω 1)
    (hP : coeL2 dim Ω (negative dim Ω a) ∈ P)
    (hQ : coeL2 dim Ω (negative dim Ω b) ∈ Q)
    (hSame : mass dim Ω (negative dim Ω b) = mass dim Ω (negative dim Ω a))
    (hProduct : mass dim Ω (negative dim Ω (a * b)) = mass dim Ω (negative dim Ω a))
    {θ : ℝ} (hAngle : ‖P.starProjection.comp Q.starProjection - D.starProjection‖ ≤ θ) :
    |mass dim Ω (negative dim Ω a) - 1 / 2| ≤ θ := by
  let e := negative dim Ω a
  let f := negative dim Ω b
  let p := mass dim Ω e
  have he := negative_isEvent dim Ω a ha ha2
  have hf := negative_isEvent dim Ω b hb hb2
  have hp : 0 < p := by
    apply mass_pos dim Ω he
    intro h
    change (1 / 2 : ℂ) • (1 - a) = 0 at h
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm
  have hcv := event_covariance_le dim Ω P Q D hd he hf hDP hDQ hMeanA hMeanB hP hQ hAngle
  have hEq := negative_joint dim Ω a b hd
  change mass dim Ω f = p at hSame
  change mass dim Ω (negative dim Ω (a * b)) = p at hProduct
  change 2 * joint dim Ω e f = p + mass dim Ω f -
    mass dim Ω (negative dim Ω (a * b)) at hEq
  rw [hSame, hProduct] at hEq
  have hj : joint dim Ω e f = p / 2 := by linarith
  change |joint dim Ω e f - p * mass dim Ω f| ≤
    θ * Real.sqrt (p * (1 - p)) *
      Real.sqrt (mass dim Ω f * (1 - mass dim Ω f)) at hcv
  have hpvar : 0 ≤ p * (1 - p) := by
    change 0 ≤ mass dim Ω e * (1 - mass dim Ω e)
    rw [← variance_eq dim Ω he hd]
    positivity
  rw [hj, hSame, mul_assoc, Real.mul_self_sqrt hpvar, ← pow_two] at hcv
  exact separation_of_covariance hp ((norm_nonneg _).trans hAngle) hcv

section Actual

open TracialUnitaryQuotient TracialSpanAngle HilbertSubgroupProjection
open CorrectedCodeMatrixAction ElementaryBlockColumns BinarySpanAngle BinarySpanStabilizers
open ElementaryCoordinateAngle

variable {I A : Type} [Fintype I] [DecidableEq I] [Ring A] [CharP A 2]
variable (φ : elementary I A →* GroupQuotient Ω dim)

local notation "Ufil" => exactIso dim Ω φ
local notation "Sfix" => fixed Ufil
local notation "EE" => HilbertSubgroupProjection.expectation Ufil
local notation "mneg" => fun x : E dim Ω => mass dim Ω (negative dim Ω x)
local notation "eneg" => fun x : E dim Ω => coeL2 dim Ω (negative dim Ω x)

/-- The manuscript's separation bound for actual tracial-limit signs.
Ergodicity is required on the two relevant center indicators, not on the
entire ambient tracial algebra where additional invariants may remain. -/
theorem tracial_codeword_separation
    (V W : Submodule (ZMod 2) (BinaryAdaptedCoordinates.Columns (I := I)))
    (hr : 10 ^ (12 : ℕ) ≤ Fintype.card I)
    (hV : Module.finrank (ZMod 2) V ≤ 2) (hW : Module.finrank (ZMod 2) W ≤ 2) (hDisj : V ⊓ W = ⊥)
    (hKaz : ∀ (L : Set I) [Fintype (ElementaryTupleFixedGeometry.Complement L)],
      ∀ x ∈ (Sfix (diagonal L))ᗮ, ∃ g : DiagRoot (A := A) L,
        (1 / 1000 : ℝ) / Real.sqrt (Fintype.card (ElementaryTupleFixedGeometry.Complement L)) *
          ‖x‖ ≤ ‖TracialCompletionAction.action dim Ω φ (g.operator L) x - x‖)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i)
    {a b : E dim Ω}
    (ha : star a = a) (ha2 : a * a = 1) (hb : star b = b) (hb2 : b * b = 1) (hne : a ≠ 1)
    (hMeanA : EE ⊤ (eneg a) = (mneg a : ℂ) • coeL2 dim Ω 1)
    (hMeanB : EE ⊤ (eneg b) = (mneg b : ℂ) • coeL2 dim Ω 1)
    (hA : eneg a ∈ Sfix (spanStabilizer V)) (hB : eneg b ∈ Sfix (spanStabilizer W))
    (hSame : mneg b = mneg a) (hProduct : mneg (a * b) = mneg a) :
    |mneg a - 1 / 2| ≤ 1 / 10000 := by
  have hAngle := tracial_arbitrary_projection_angle dim Ω φ V W hr hV hW hKaz
  rw [hDisj, spanStabilizer_bot] at hAngle
  exact exact_sign_separation dim Ω (Sfix (spanStabilizer V))
    (Sfix (spanStabilizer W)) (Sfix ⊤) hd ha ha2 hb hb2 hne (fixed_anti Ufil le_top)
    (fixed_anti Ufil le_top) hMeanA hMeanB hA hB hSame hProduct hAngle

end Actual

end Papers.LowTotalDegree.BCSHalting.TracialSignSeparation
