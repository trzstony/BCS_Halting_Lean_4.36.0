module

public import Papers.LowTotalDegree.BCSHalting.TracialCompletionAction
public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.LowTotalDegree.BCSHalting.HilbertCompletionAction
import Mathlib.Tactic

/-! Completion of the concrete tracial inner product and its exact
isometric action, including the closed fixed-vector projection. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialHilbertAction

open Filter UniformSpace TracialMatrixQuotient TracialLimitFunctional
open TracialQuotientAction TracialActionGeometry
open TracialUnitaryQuotient (GroupQuotient)
open scoped InnerProductSpace

export TracialCompletionAction (E L2 action completedNorm completedInner)
open TracialDenseAction (actionIso)

variable {ι G : Type} (dim : ι → ℕ) (Ω : Ultrafilter ι)

def coeL2 (a : E dim Ω) : L2 dim Ω := (a : Completion (E dim Ω))

def actValue [Monoid G] (φ : G →* GroupQuotient Ω dim) (g : G) (a : L2 dim Ω) :
    L2 dim Ω := (action dim Ω φ g).toLinearMap.toFun a

def denseValue [Monoid G] (φ : G →* GroupQuotient Ω dim) (g : G) (a : E dim Ω) :
    E dim Ω := (exactAction dim (↑Ω : Filter ι) φ g).toEquiv.toFun a

abbrev action_coe [Monoid G] (φ : G →* GroupQuotient Ω dim) (g : G) (a : E dim Ω) :=
  HilbertCompletedProjection.action_coe (TracialDenseAction.actionOnDense dim Ω φ) g a

abbrev fixedExpectation [Monoid G] (φ : G →* GroupQuotient Ω dim) :=
  HilbertCompletedProjection.project (TracialDenseAction.actionOnDense dim Ω φ)

def traceVector : L2 dim Ω := coeL2 dim Ω 1

abbrev traceVector_fixed [Monoid G] (φ : G →* GroupQuotient Ω dim) :=
  HilbertCompletedProjection.coe_fixed (TracialDenseAction.actionOnDense dim Ω φ) 1
    (fun g => (exactAction dim (↑Ω : Filter ι) φ g).map_one)

abbrev expectation_traceVector [Monoid G] (φ : G →* GroupQuotient Ω dim) :=
  HilbertCompletedProjection.project_inner (TracialDenseAction.actionOnDense dim Ω φ) 1
    (fun g => (exactAction dim (↑Ω : Filter ι) φ g).map_one)

end Papers.LowTotalDegree.BCSHalting.TracialHilbertAction
