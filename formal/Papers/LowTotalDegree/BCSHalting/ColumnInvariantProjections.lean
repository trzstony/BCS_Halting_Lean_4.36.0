module

public import Papers.LowTotalDegree.BCSHalting.CommutingColumnProjections
import Mathlib.Tactic

/-! Commuting column actions yield commuting orthogonal projections onto
their fixed spaces. Projection naturality follows from normalization
of the fixed space, for use with the complementary block action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ColumnInvariantProjections

open CommutingColumnProjections
open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any linear isometry preserving a closed subspace in both directions
commutes with its orthogonal projection. -/
theorem projection_natural (E : H ≃ₗᵢ[ℝ] H) (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (h : W.map E.toLinearEquiv.toLinearMap = W) (x : H) :
    E (W.starProjection x) = W.starProjection (E x) := by
  have h' := E.toLinearIsometry.map_starProjection' W x
  change E (W.starProjection x) = (W.map E.toLinearEquiv.toLinearMap).starProjection (E x) at h'
  simpa only [h] using h'

variable {C : X → Type*}

/-- A commuting family of column actions, with the fixed subspaces
given by their exact invariance tests. -/
structure ColumnAction where
  act : ∀ i, C i → H ≃ₗᵢ[ℝ] H
  fixed : X → Submodule ℝ H
  [orthogonal : ∀ i, (fixed i).HasOrthogonalProjection]
  mem_fixed : ∀ i x, x ∈ fixed i ↔ ∀ g, act i g x = x
  commute : ∀ i j, i ≠ j → ∀ g h x, act i g (act j h x) = act j h (act i g x)

attribute [instance] ColumnAction.orthogonal

variable (D : ColumnAction (H := H) (C := C))

theorem column_maps_fixed (i j : X) (hij : i ≠ j) (g : C j) :
    (D.fixed i).map (D.act j g).toLinearEquiv.toLinearMap = D.fixed i := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (D.mem_fixed i _).2
    intro a
    change D.act i a (D.act j g y) = D.act j g y
    rw [D.commute i j hij a g, (D.mem_fixed i y).1 hy a]
  · intro hx
    refine ⟨(D.act j g).symm x, ?_, (D.act j g).apply_symm_apply x⟩
    apply (D.mem_fixed i _).2
    intro a
    apply (D.act j g).injective
    rw [← D.commute i j hij a g, (D.act j g).apply_symm_apply,
      (D.mem_fixed i x).1 hx a]

theorem column_action_projection_commute (i j : X) (hij : i ≠ j) (g : C j) (x : H) :
    D.act j g ((D.fixed i).starProjection x) =
      (D.fixed i).starProjection (D.act j g x) :=
  projection_natural _ _ (column_maps_fixed D i j hij g) x

theorem column_projection_preserves_fixed (i j : X) (hij : i ≠ j) {x : H}
    (hx : x ∈ D.fixed j) : (D.fixed i).starProjection x ∈ D.fixed j := by
  apply (D.mem_fixed j _).2
  intro g
  rw [column_action_projection_commute D i j hij g, (D.mem_fixed j x).1 hx g]

/-- Two projections commute because each preserves both the fixed
subspace and its orthogonal complement for the other column. -/
theorem column_projection_commute (i j : X) (x : H) :
    (D.fixed i).starProjection ((D.fixed j).starProjection x) =
      (D.fixed j).starProjection ((D.fixed i).starProjection x) := by
  by_cases h : i = j
  · rw [h]
  · have hij : i ≠ j := h
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact column_projection_preserves_fixed D i j hij ((D.fixed j).orthogonalProjectionOnto x).2
    · intro y hy
      rw [← map_sub, Submodule.inner_starProjection_left_eq_right]
      exact Submodule.starProjection_inner_eq_zero _ _
        (column_projection_preserves_fixed D i j hij hy)

def family : Family X H where
  proj i := (D.fixed i).starProjection.toLinearMap
  commute i j := (LinearMap.ext fun x => column_projection_commute D i j x)
  idempotent i := LinearMap.ext fun x =>
    (Submodule.starProjection_eq_self_iff.mpr ((D.fixed i).orthogonalProjectionOnto x).2)
  symmetric i := (D.fixed i).inner_starProjection_left_eq_right

/-- The family product is the projection onto vectors fixed by all
column actions. -/
theorem project_columns_eq_fixed [Fintype X] (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (hW : ∀ x, x ∈ W ↔ ∀ i g, D.act i g x = x) (x : H) :
    project (family D) Finset.univ x = W.starProjection x := by
  apply project_univ_eq_starProjection (family D) W _ x
  intro y
  rw [hW]
  constructor
  · intro hy i
    exact Submodule.starProjection_eq_self_iff.mpr ((D.mem_fixed i y).2 (hy i))
  · intro hy i
    exact (D.mem_fixed i y).1 (Submodule.starProjection_eq_self_iff.mp (hy i))

end Papers.LowTotalDegree.BCSHalting.ColumnInvariantProjections
