module

public import Papers.LowTotalDegree.BCSHalting.TracialBoundedExpectation
public import Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
import Mathlib.Tactic

/-! On a nonprincipal quotient over the precision sequence, the fixed
L² projection returns a bounded algebra element. This gives a
trace-preserving linear algebra-valued projection onto the exact
invariants, characterized by its inner products with invariant elements. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation

open Filter UniformSpace TracialMatrixQuotient TracialLimitFunctional
open TracialHilbertAction TracialBoundedExpectation TracialActionGeometry
open TracialL2Projection
open scoped InnerProductSpace
open TracialQuotientAction (exactAction)
open TracialUnitaryQuotient (GroupQuotient)

variable {G : Type} [Monoid G] (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable (hΩ : (Ω : Filter ℕ) ≤ atTop) (φ : G →* GroupQuotient (↑Ω : Filter ℕ) dim)

set_option maxHeartbeats 1000000 in
-- Expose one matrix representative before applying boundedness preservation.
include hΩ in
theorem exists_expectation (a : E dim Ω) :
    ∃ b : E dim Ω, coeL2 dim Ω b = projectValue dim Ω φ (coeL2 dim Ω a) := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    obtain ⟨K, hK, hA⟩ := A.property
    obtain ⟨B, _, hB⟩ := expectation_preserves_bound dim Ω hΩ φ K hK A hA
    exact ⟨q dim (↑Ω : Filter ℕ) B, hB⟩

def expectation (a : E dim Ω) : E dim Ω :=
  (exists_expectation dim Ω hΩ φ a).choose

theorem coe_expectation (a : E dim Ω) :
    coeL2 dim Ω (expectation dim Ω hΩ φ a) =
      projectValue dim Ω φ (coeL2 dim Ω a) :=
  (exists_expectation dim Ω hΩ φ a).choose_spec

theorem coeL2_injective : Function.Injective (coeL2 dim Ω) :=
  Completion.coe_injective (E dim Ω)

theorem coeL2_add (a b : E dim Ω) :
    coeL2 dim Ω (a + b) = coeL2 dim Ω a + coeL2 dim Ω b :=
  Completion.coe_add a b

theorem coeL2_smul (c : ℂ) (a : E dim Ω) :
    coeL2 dim Ω (c • a) = c • coeL2 dim Ω a :=
  Completion.coe_smul c a

theorem projectValue_add (a b : L2 dim Ω) :
    projectValue dim Ω φ (a + b) = projectValue dim Ω φ a + projectValue dim Ω φ b :=
  (project dim Ω φ).map_add a b

theorem projectValue_smul (r : ℂ) (a : L2 dim Ω) :
    projectValue dim Ω φ (r • a) = r • projectValue dim Ω φ a :=
  (project dim Ω φ).map_smul r a

def expectationLinear : E dim Ω →ₗ[ℂ] E dim Ω where
  toFun := expectation dim Ω hΩ φ
  map_add' a b := by
    apply coeL2_injective dim Ω
    rw [coeL2_add, coe_expectation, coe_expectation, coe_expectation, coeL2_add, projectValue_add]
  map_smul' r a := by
    apply coeL2_injective dim Ω
    change coeL2 dim Ω (expectation dim Ω hΩ φ (r • a)) =
      coeL2 dim Ω (r • expectation dim Ω hΩ φ a)
    rw [coeL2_smul, coe_expectation, coe_expectation, coeL2_smul, projectValue_smul]

theorem inner_coeL2 (a b : E dim Ω) :
    ⟪coeL2 dim Ω a, coeL2 dim Ω b⟫_ℂ = traceFun dim Ω (star a * b) :=
  (Completion.inner_coe a b).trans (TracialDenseAction.inner_eq_trace dim Ω a b)

theorem actValue_coeL2 (g : G) (a : E dim Ω) :
    actValue dim Ω φ g (coeL2 dim Ω a) =
      coeL2 dim Ω (exactAction dim (↑Ω : Filter ℕ) φ g a) :=
  action_coe dim Ω φ g a

theorem actValue_project (a : L2 dim Ω) (g : G) :
    actValue dim Ω φ g (projectValue dim Ω φ a) = projectValue dim Ω φ a :=
  HilbertFixedProjection.expectation_fixed (action dim Ω φ) a g

/-- Every value of the conditional expectation is an algebra invariant. -/
theorem expectation_invariant (a : E dim Ω) (g : G) :
    exactAction dim (↑Ω : Filter ℕ) φ g (expectation dim Ω hΩ φ a) =
      expectation dim Ω hΩ φ a := by
  apply coeL2_injective dim Ω
  rw [← actValue_coeL2, coe_expectation, actValue_project]

/-- The algebra expectation is characterized by its trace pairing
against invariant elements. -/
theorem expectation_pairing (a b : E dim Ω)
    (hb : ∀ g, exactAction dim (↑Ω : Filter ℕ) φ g b = b) :
    traceFun dim Ω (star b * expectation dim Ω hΩ φ a) = traceFun dim Ω (star b * a) := by
  have hfix (g : G) : action dim Ω φ g (coeL2 dim Ω b) = coeL2 dim Ω b :=
    (actValue_coeL2 dim Ω φ g b).trans (congrArg (coeL2 dim Ω) (hb g))
  have h : ⟪coeL2 dim Ω b, projectValue dim Ω φ (coeL2 dim Ω a)⟫_ℂ =
      ⟪coeL2 dim Ω b, coeL2 dim Ω a⟫_ℂ :=
    HilbertFixedProjection.expectation_inner (action dim Ω φ)
      (coeL2 dim Ω a) (coeL2 dim Ω b) hfix
  rw [← inner_coeL2, ← inner_coeL2, coe_expectation]
  exact h

theorem expectation_trace (a : E dim Ω) :
    traceFun dim Ω (expectation dim Ω hΩ φ a) = traceFun dim Ω a := by
  have h := expectation_pairing dim Ω hΩ φ a 1
    (fun g => (exactAction dim (↑Ω : Filter ℕ) φ g).map_one)
  simpa only [star_one, one_mul] using h

end Papers.LowTotalDegree.BCSHalting.TracialConditionalExpectation
