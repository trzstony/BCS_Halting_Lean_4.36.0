module

public import Papers.LowTotalDegree.BCSHalting.TracialCenterSignModule
public import Papers.LowTotalDegree.BCSHalting.TracialSignIndicators
public import Papers.LowTotalDegree.BCSHalting.ComplexSpanAngle
public import Papers.LowTotalDegree.BCSHalting.HilbertOrbitExpectation
import Mathlib.Tactic

/-! The closed span of the concrete center signs is invariant under
an exact action that preserves those signs. The ambient fixed-vector
projection preserves it, so ergodicity inside this center suffices to
identify the conditional mean of an event. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCenterInvariantL2

open Filter UniformSpace CenterSignRounding TracialHilbertAction TracialQuotientAction
open TracialCenterSignModule TracialSignIndicators TracialLimitFunctional
open TracialUnitaryQuotient (GroupQuotient)
open HilbertSubgroupProjection ComplexSpanAngle
open scoped InnerProductSpace

variable {ι : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)
variable {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (A : ∀ i, Atoms (J i) (Fin (dim i)))

abbrev Signs := signSubgroup dim (Ω : Filter ι) A

def signElement (x : Signs dim Ω A) : E dim Ω :=
  (embedUnits dim (Ω : Filter ι) x.val).val

def signVector (x : Signs dim Ω A) : L2 dim Ω := coeL2 dim Ω (signElement dim Ω A x)

def centerSpace : Submodule ℂ (L2 dim Ω) :=
  (Submodule.span ℂ (Set.range (signVector dim Ω A))).topologicalClosure

theorem signVector_mem (x : Signs dim Ω A) :
    signVector dim Ω A x ∈ centerSpace dim Ω A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩)

theorem one_mem_center : coeL2 dim Ω 1 ∈ centerSpace dim Ω A := by
  have h := signVector_mem dim Ω A (1 : Signs dim Ω A)
  simpa only [signVector, signElement, Subgroup.coe_one, map_one, Units.val_one] using h

theorem negative_mem_center (x : Signs dim Ω A) :
    coeL2 dim Ω (negative dim Ω (signElement dim Ω A x)) ∈ centerSpace dim Ω A := by
  unfold negative coeL2
  rw [Completion.coe_smul, Completion.coe_sub]
  exact (centerSpace dim Ω A).smul_mem _
    ((centerSpace dim Ω A).sub_mem (one_mem_center dim Ω A) (signVector_mem dim Ω A x))

variable {G : Type} [Group G] (φ : G →* GroupQuotient Ω dim)

def PreservesSigns : Prop := ∀ g x, x ∈ Signs dim Ω A →
  φ g * x * (φ g)⁻¹ ∈ Signs dim Ω A

def tracialIso : G →* (L2 dim Ω ≃ₗᵢ[ℂ] L2 dim Ω) :=
  ofGroupIsometries (action dim Ω φ)

theorem signElement_conj (g : G) (x : Signs dim Ω A)
    (h : PreservesSigns dim Ω A φ) :
    exactAction dim (Ω : Filter ι) φ g (signElement dim Ω A x) =
      signElement dim Ω A ⟨φ g * x.val * (φ g)⁻¹, h g _ x.property⟩ := by
  rw [exactAction_apply]
  simp only [signElement, map_mul, map_inv, Units.val_mul]
  rfl

theorem signVector_conj (g : G) (x : Signs dim Ω A)
    (h : PreservesSigns dim Ω A φ) :
    tracialIso dim Ω φ g (signVector dim Ω A x) =
      signVector dim Ω A ⟨φ g * x.val * (φ g)⁻¹, h g _ x.property⟩ := by
  change action dim Ω φ g (coeL2 dim Ω (signElement dim Ω A x)) = _
  calc
    _ = coeL2 dim Ω (exactAction dim (Ω : Filter ι) φ g (signElement dim Ω A x)) :=
      action_coe dim Ω φ g (signElement dim Ω A x)
    _ = _ := congrArg (coeL2 dim Ω) (signElement_conj dim Ω A φ g x h)

theorem center_invariant (h : PreservesSigns dim Ω A φ) (g : G) {x : L2 dim Ω}
    (hx : x ∈ centerSpace dim Ω A) : tracialIso dim Ω φ g x ∈ centerSpace dim Ω A := by
  let W := Submodule.span ℂ (Set.range (signVector dim Ω A))
  let F := (tracialIso dim Ω φ g).toLinearIsometry.toContinuousLinearMap
  have hFW : W.map F.toLinearMap ≤ W := by
    change (Submodule.span ℂ _).map F.toLinearMap ≤ _
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    change tracialIso dim Ω φ g (signVector dim Ω A f) ∈ W
    rw [signVector_conj dim Ω A φ g f h]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact ((W.topologicalClosure_map F).trans (Submodule.topologicalClosure_mono hFW))
    ⟨x, hx, rfl⟩

theorem center_projection_mem (h : PreservesSigns dim Ω A φ) (P : Subgroup G)
    {x : L2 dim Ω} (hx : x ∈ centerSpace dim Ω A) :
    expectation (tracialIso dim Ω φ) P x ∈ centerSpace dim Ω A := by
  let U := (action dim Ω φ).comp P.subtype
  have hF : HilbertFixedProjection.fixedSubspace U = fixed (tracialIso dim Ω φ) P := by
    apply SetLike.ext
    intro y
    rw [HilbertFixedProjection.mem_fixedSubspace_iff, mem_fixed]
    exact ⟨fun hy g hg => hy ⟨g, hg⟩, fun hy g => hy g.val g.property⟩
  have hEq : HilbertFixedProjection.expectation U = expectation (tracialIso dim Ω φ) P := by
    ext y
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hF]
      exact HilbertFixedProjection.expectation_mem U y
    · intro z hz
      rw [← hF] at hz
      exact Submodule.starProjection_inner_eq_zero y z hz
  rw [← hEq]
  apply HilbertOrbitExpectation.expectation_in_invariant_convex U x
    (centerSpace dim Ω A) hx (Submodule.isClosed_topologicalClosure _)
  · exact ((centerSpace dim Ω A).restrictScalars ℝ).convex
  · intro g y hy
    exact center_invariant dim Ω A φ h g.val hy

theorem center_project_eq_mean (h : PreservesSigns dim Ω A φ)
    (hErgodic : centerSpace dim Ω A ⊓ fixed (tracialIso dim Ω φ) ⊤ ≤ ℂ ∙ coeL2 dim Ω 1)
    (hd : ∀ᶠ i in (Ω : Filter ι), 0 < dim i) {e : E dim Ω} (he : IsEvent dim Ω e)
    (hx : coeL2 dim Ω e ∈ centerSpace dim Ω A) :
    expectation (tracialIso dim Ω φ) ⊤ (coeL2 dim Ω e) =
      (mass dim Ω e : ℂ) • coeL2 dim Ω 1 := by
  let D := fixed (tracialIso dim Ω φ) ⊤
  let x := coeL2 dim Ω e
  let u := coeL2 dim Ω (1 : E dim Ω)
  have hx' : D.starProjection x ∈ centerSpace dim Ω A :=
    center_projection_mem dim Ω A φ h ⊤ hx
  have hD : D.starProjection x ∈ D := (D.orthogonalProjectionOnto x).property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hErgodic ⟨hx', hD⟩)
  have hu : u ∈ D := fun g _ => traceVector_fixed dim Ω φ g
  have hi : ⟪u, D.starProjection x⟫_ℂ = ⟪u, x⟫_ℂ := by
    rw [← D.inner_starProjection_left_eq_right, D.starProjection_eq_self_iff.mpr hu]
  have hu1 : ⟪u, u⟫_ℂ = 1 := by
    change ⟪coeL2 dim Ω 1, coeL2 dim Ω 1⟫_ℂ = 1
    rw [inner_one, trace_one dim Ω hd]
  change c • u = D.starProjection x at hc
  rw [← hc, inner_smul_right, hu1, mul_one] at hi
  change c = ⟪coeL2 dim Ω 1, coeL2 dim Ω e⟫_ℂ at hi
  rw [inner_one, trace_eq_mass dim Ω he] at hi
  change D.starProjection x = (mass dim Ω e : ℂ) • u
  rw [← hc, hi]

end Papers.LowTotalDegree.BCSHalting.TracialCenterInvariantL2
