module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! The invariant vectors of a family of linear isometries form a closed
subspace. Their orthogonal projection is the L² conditional expectation
in the actual tracial action application. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection

open scoped InnerProductSpace

variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : G → H →ₗᵢ[ℂ] H)

def fixedSubspace : Submodule ℂ H :=
  ⨅ g, ((U g).toContinuousLinearMap - ContinuousLinearMap.id ℂ H).ker

theorem mem_fixedSubspace_iff (v : H) : v ∈ fixedSubspace U ↔ ∀ g, U g v = v := by
  rw [fixedSubspace, Submodule.mem_iInf]
  constructor
  · intro h g
    have hg := LinearMap.mem_ker.mp (h g)
    change U g v - v = 0 at hg
    exact sub_eq_zero.mp hg
  · intro h g
    apply LinearMap.mem_ker.mpr
    change U g v - v = 0
    exact sub_eq_zero.mpr (h g)

theorem fixedSubspace_isClosed : IsClosed (fixedSubspace U : Set H) := by
  have h : (fixedSubspace U : Set H) = ⋂ g, {v : H | U g v = v} := by
    ext v
    rw [Set.mem_iInter]
    exact mem_fixedSubspace_iff U v
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (U g).continuous continuous_id

variable [CompleteSpace H]

instance : (fixedSubspace U).HasOrthogonalProjection := by
  let _ : CompleteSpace (fixedSubspace U) := (fixedSubspace_isClosed U).completeSpace_coe
  infer_instance

def expectation : H →L[ℂ] H := (fixedSubspace U).starProjection

theorem expectation_mem (v : H) : expectation U v ∈ fixedSubspace U :=
  (fixedSubspace U).orthogonalProjectionOnto v |>.property

theorem expectation_fixed (v : H) (g : G) :
    U g (expectation U v) = expectation U v :=
  (mem_fixedSubspace_iff U _).1 (expectation_mem U v) g

theorem expectation_eq_self {v : H} (hv : ∀ g, U g v = v) :
    expectation U v = v :=
  (fixedSubspace U).starProjection_eq_self_iff.2 ((mem_fixedSubspace_iff U v).2 hv)

theorem expectation_idempotent (v : H) : expectation U (expectation U v) = expectation U v :=
  expectation_eq_self U (expectation_fixed U v)

theorem expectation_residual_orthogonal (v : H) :
    v - expectation U v ∈ (fixedSubspace U)ᗮ :=
  (fixedSubspace U).sub_starProjection_mem_orthogonal v

theorem expectation_contracts (v : H) : ‖expectation U v‖ ≤ ‖v‖ := by
  apply ((expectation U).le_opNorm v).trans
  have h := mul_le_mul_of_nonneg_right (fixedSubspace U).starProjection_norm_le (norm_nonneg v)
  simpa only [expectation, one_mul] using h

/-- Inner products against invariant vectors are unchanged by the
orthogonal conditional expectation. -/
theorem expectation_inner (v w : H) (hw : ∀ g, U g w = w) :
    ⟪w, expectation U v⟫_ℂ = ⟪w, v⟫_ℂ := by
  let K := fixedSubspace U
  let w' : K := ⟨w, (mem_fixedSubspace_iff U w).2 hw⟩
  have h := K.inner_orthogonalProjectionOnto_eq_of_mem_left w' v
  change ⟪(w' : H), (K.orthogonalProjectionOnto v : H)⟫_ℂ = ⟪(w' : H), v⟫_ℂ
  exact (K.coe_inner _ _).symm.trans h

/-- The averaging projection also absorbs each isometry on its input. -/
theorem expectation_absorbs (g : G) (v : H) : expectation U (U g v) = expectation U v := by
  let w := expectation U (U g v) - expectation U v
  have hw := (mem_fixedSubspace_iff U w).1 ((fixedSubspace U).sub_mem
    (expectation_mem U (U g v)) (expectation_mem U v))
  have hU : ⟪w, U g v⟫_ℂ = ⟪w, v⟫_ℂ := by
    conv_lhs => rw [← hw g, (U g).inner_map_map]
  have h : ⟪w, w⟫_ℂ = 0 := by
    change ⟪w, expectation U (U g v) - expectation U v⟫_ℂ = 0
    rw [inner_sub_right, expectation_inner U (U g v) w hw, expectation_inner U v w hw,
      hU, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

end Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
