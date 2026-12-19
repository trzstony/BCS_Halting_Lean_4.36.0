module

public import Papers.LowTotalDegree.BCSHalting.TracialDenseAction
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.LowTotalDegree.BCSHalting.HilbertCompletedProjection
import Mathlib.Tactic

/-! Completion of the concrete tracial inner product and its exact
isometric action, including the closed fixed-vector projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCompletionAction

open Filter UniformSpace TracialMatrixQuotient TracialLimitFunctional
open TracialQuotientAction TracialActionGeometry
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace

variable {ι G : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

abbrev E := TracialDenseAction.E dim Ω
/-- A separate head symbol for the completed space keeps typeclass
search from unfolding the dependent matrix quotient. -/
def L2 := Completion (E dim Ω)

instance completedNorm : NormedAddCommGroup (L2 dim Ω) :=
  Completion.instNormedAddCommGroup (E dim Ω)

instance completedAddCommGroup : AddCommGroup (L2 dim Ω) :=
  (completedNorm dim Ω).toAddCommGroup

instance completedSpace : CompleteSpace (L2 dim Ω) :=
  inferInstanceAs (CompleteSpace (Completion (E dim Ω)))

instance completedCoe : Coe (E dim Ω) (L2 dim Ω) where
  coe a := (a : Completion (E dim Ω))

instance completedNormedSpace : NormedSpace ℂ (L2 dim Ω) :=
  Completion.instNormedSpace ℂ (E dim Ω)

instance completedModule : Module ℂ (L2 dim Ω) :=
  (completedNormedSpace dim Ω).toModule

instance completedInner : InnerProductSpace ℂ (L2 dim Ω) :=
  Completion.innerProductSpace (𝕜 := ℂ) (E := E dim Ω)

open TracialDenseAction (actionOnDense actionIso)

/-- An exact unitary action on the completed tracial Hilbert space. -/
def action [Monoid G] (φ : G →* GroupQuotient Ω dim) :
    G →* (L2 dim Ω →ₗᵢ[ℂ] L2 dim Ω) :=
  HilbertCompletedProjection.action (actionOnDense dim Ω φ)

end Papers.LowTotalDegree.BCSHalting.TracialCompletionAction
