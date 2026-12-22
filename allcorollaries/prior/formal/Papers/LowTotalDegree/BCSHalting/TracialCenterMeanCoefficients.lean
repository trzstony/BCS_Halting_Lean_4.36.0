module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterInvariantL2
public import Papers.LowTotalDegree.BCSHalting.TracialCoordinateClosed
public import Papers.LowTotalDegree.BCSHalting.CenterCoefficientBall
public import Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation
import Mathlib.Tactic

/-! An actual subgroup conditional expectation of an internal sign
has an internal real-center representative with all coefficients in
[-1,1]. The argument uses the closed convex hull of the *sign's orbit*;
it does not assume the whole center ball is invariant in advance. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients

open Filter UniformSpace Matrix TracialMatrixQuotient TracialHilbertAction
open CenterSignRounding CenterCoefficientBall TracialCenterSignModule
open TracialCenterInvariantL2 TracialDenseBounds TracialBoundedClosure TracialBoundedAlgebra
open HilbertSubgroupProjection
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def coefficientBox (i : ℕ) (X : M dim i) : Prop :=
  ∃ f : J i → ℝ, (∀ j, |f j| ≤ 1) ∧ X = form (Z i) f

def box : Set (L2 dim Ω) :=
  TracialCoordinateClosed.carrier dim (coefficientBox dim Z) (dense dim Ω) 1

theorem box_closed (hΩ : (Ω : Filter ℕ) ≤ atTop) : IsClosed (box dim Ω Z) :=
  TracialCoordinateClosed.carrier_closed_local dim (coefficientBox dim Z)
    (Ω : Filter ℕ) (tendsto_id.mono_left hΩ) (dense dim Ω) (dense_dist_limit dim Ω) 1 (by norm_num)

theorem box_convex : Convex ℝ (box dim Ω Z) := by
  rintro _ ⟨X, hX, hLocX, rfl⟩ _ ⟨Y, hY, hLocY, rfl⟩ a b ha hb hab
  refine ⟨(a : ℂ) • X + (b : ℂ) • Y, bound_combo dim X Y hX hY ha hb hab, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, hf'⟩ := hLocX i
    obtain ⟨g, hg, hg'⟩ := hLocY i
    refine ⟨fun j => a * f j + b * g j,
      fun j => convex_abs_unit _ _ _ _ (hf j) (hg j) ha hb hab, ?_⟩
    change (a : ℂ) • X.val i + (b : ℂ) • Y.val i = _
    rw [hf', hg', form_add, form_smul, form_smul]
  · change denseLinear dim Ω ((a : ℂ) • X + (b : ℂ) • Y) = _
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_add, map_smul]
    rfl

theorem sign_in_box (a : Signs dim Ω Z) : signVector dim Ω Z a ∈ box dim Ω Z := by
  obtain ⟨z, hz⟩ := a.property
  let U := bitUnits dim Z z.toAdd
  let X := unitaryMatrix dim U
  have hLoc (i : ℕ) : coefficientBox dim Z i (X.val i) := by
    refine ⟨fun j => phase (z.toAdd i j), fun j => ?_, bitUnits_apply dim Z z.toAdd i⟩
    rw [← Real.sqrt_sq_eq_abs, phase_sq, Real.sqrt_one]
  have hBound : BoundBy dim 1 X := by
    intro i Y
    obtain ⟨f, hf, hf'⟩ := hLoc i
    rw [hf', one_mul]
    exact ⟨form_left_contraction (Z i) f hf Y, form_right_contraction (Z i) f hf Y⟩
  refine ⟨X, hBound, hLoc, ?_⟩
  have hz' : TracialUnitaryQuotient.q (Ω : Filter ℕ) dim U = a.val := hz
  change coeL2 dim Ω (q dim (Ω : Filter ℕ) X) =
    coeL2 dim Ω ((TracialQuotientAction.embedUnits dim (Ω : Filter ℕ) a.val).val)
  rw [← hz', TracialQuotientAction.embedUnits_mk]
  rfl

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

theorem subgroup_projection_eq (P : Subgroup G) :
    HilbertFixedProjection.expectation ((action dim Ω φ).comp P.subtype) =
      expectation (tracialIso dim Ω φ) P := by
  let U := (action dim Ω φ).comp P.subtype
  have hF : HilbertFixedProjection.fixedSubspace U = fixed (tracialIso dim Ω φ) P := by
    apply SetLike.ext
    intro y
    rw [HilbertFixedProjection.mem_fixedSubspace_iff, mem_fixed]
    exact ⟨fun hy g hg => hy ⟨g, hg⟩, fun hy g => hy g.val g.property⟩
  ext y
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hF]
    exact HilbertFixedProjection.expectation_mem U y
  · intro z hz
    rw [← hF] at hz
    exact Submodule.starProjection_inner_eq_zero y z hz

theorem projected_sign_in_box (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G) (a : Signs dim Ω Z) :
    expectation (tracialIso dim Ω φ) P (signVector dim Ω Z a) ∈ box dim Ω Z := by
  let U := (action dim Ω φ).comp P.subtype
  let x := signVector dim Ω Z a
  have hOrbit : HilbertOrbitExpectation.orbit U x ⊆ box dim Ω Z := by
    rintro _ ⟨g, rfl⟩
    change tracialIso dim Ω φ g.val (signVector dim Ω Z a) ∈ box dim Ω Z
    rw [signVector_conj dim Ω Z φ g.val a hPres]
    exact sign_in_box dim Ω Z _
  rw [← subgroup_projection_eq dim Ω φ P]
  exact closure_minimal (convexHull_min hOrbit (box_convex dim Ω Z))
    (box_closed dim Ω Z hΩ) (HilbertOrbitExpectation.expectation_mem_orbitHull U x)

theorem projected_sign_coefficients (hΩ : (Ω : Filter ℕ) ≤ atTop)
    (hPres : PreservesSigns dim Ω Z φ) (P : Subgroup G) (a : Signs dim Ω Z) :
    ∃ (Y : BSeq dim) (f : ∀ i, J i → ℝ), (∀ i j, |f i j| ≤ 1) ∧
      (∀ i, Y.val i = form (Z i) (f i)) ∧
      q dim (Ω : Filter ℕ) Y = TracialConditionalExpectation.expectation dim Ω hΩ
        (φ.comp P.subtype) (signElement dim Ω Z a) := by
  obtain ⟨Y, _, hLoc, hEq⟩ := projected_sign_in_box dim Ω Z φ hΩ hPres P a
  choose f hf hy using hLoc
  refine ⟨Y, f, hf, hy, ?_⟩
  apply TracialConditionalExpectation.coeL2_injective dim Ω
  rw [TracialConditionalExpectation.coe_expectation]
  change dense dim Ω Y = HilbertFixedProjection.expectation ((action dim Ω φ).comp P.subtype)
    (signVector dim Ω Z a)
  rw [subgroup_projection_eq dim Ω φ P]
  exact hEq

end Papers.LowTotalDegree.BCSHalting.TracialCenterMeanCoefficients
