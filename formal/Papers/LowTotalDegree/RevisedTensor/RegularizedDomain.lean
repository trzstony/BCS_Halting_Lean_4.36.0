module

public import Papers.LowTotalDegree.RevisedTensor.WeightedScore
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! The same compact convex regularization is used on both sides of (M10). -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Set Matrix
open scoped ComplexOrder Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Move the entire domain toward one fixed interior feasible point. -/
noncomputable def regularizedDomain (D : Set E) (p₀ : E) (η : ℝ) : Set E :=
  (fun q => (1 - η) • q + η • p₀) '' D

theorem regularizedDomain_compact [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} (hD : IsCompact D) (p₀ : E) (η : ℝ) :
    IsCompact (regularizedDomain D p₀ η) :=
  hD.image ((continuous_const.smul continuous_id).add continuous_const)

theorem regularizedDomain_convex {D : Set E} (hD : Convex ℝ D) (p₀ : E) (η : ℝ) :
    Convex ℝ (regularizedDomain D p₀ η) := by
  unfold regularizedDomain
  convert (hD.smul (1 - η)).translate (η • p₀) using 1
  ext x
  change (∃ y ∈ D, (1 - η) • y + η • p₀ = x) ↔
    ∃ y ∈ (1 - η) • D, η • p₀ + y = x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, smul_mem_smul_set hy, add_comm _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, add_comm _ _⟩

/-- A positive reference covariance makes each mixture positive definite even at an original
boundary point. Applying this to each component gives the interior of the joint domain. -/
theorem regularized_matrix_pd {I : Type*} {A B : Matrix I I ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ((1 - η) • A + η • B).PosDef :=
  (hB.smul hη).posSemidef_add (hA.smul (sub_nonneg.mpr hη'))

end Papers.LowTotalDegree.RevisedTensor
