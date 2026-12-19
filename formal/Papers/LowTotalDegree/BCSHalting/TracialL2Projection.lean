module

public import Papers.LowTotalDegree.BCSHalting.TracialCompletionAction
public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection

/-! The closed invariant subspace and its contractive projection for the
actual completed tracial matrix representation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialL2Projection

open Filter TracialCompletionAction
open TracialUnitaryQuotient (GroupQuotient)

variable {ι G : Type} [Monoid G] (dim : ι → ℕ) (Ω : Ultrafilter ι)

def fixed (φ : G →* GroupQuotient Ω dim) : Submodule ℂ (L2 dim Ω) :=
  HilbertFixedProjection.fixedSubspace (fun g => action dim Ω φ g)

def project (φ : G →* GroupQuotient Ω dim) : L2 dim Ω →L[ℂ] L2 dim Ω :=
  HilbertCompletedProjection.project (TracialDenseAction.actionOnDense dim Ω φ)

def projectValue (φ : G →* GroupQuotient Ω dim) (v : L2 dim Ω) : L2 dim Ω :=
  (project dim Ω φ).toLinearMap.toFun v

abbrev project_mem (φ : G →* GroupQuotient Ω dim) (v : L2 dim Ω) :=
  HilbertFixedProjection.expectation_mem (fun g => action dim Ω φ g) v

abbrev project_contracts (φ : G →* GroupQuotient Ω dim) (v : L2 dim Ω) :=
  HilbertFixedProjection.expectation_contracts (fun g => action dim Ω φ g) v

end Papers.LowTotalDegree.BCSHalting.TracialL2Projection
