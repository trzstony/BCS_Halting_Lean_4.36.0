module

public import Papers.LowTotalDegree.BCSHalting.HilbertFixedProjection
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! A fixed-vector conditional expectation lies in the closed convex
hull of the orbit. In particular any closed convex boundedness
constraint preserved by the action is also preserved by expectation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HilbertOrbitExpectation

open Set HilbertFixedProjection
open scoped InnerProductSpace

variable {G H : Type} [Monoid G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
variable (U : G →* (H →ₗᵢ[ℂ] H))

abbrev orbit (x : H) : Set H := Set.range fun g : G => U g x

def orbitHull (x : H) : Set H := closure (convexHull ℝ (orbit U x))

theorem orbitHull_convex (x : H) : Convex ℝ (orbitHull U x) :=
  (convex_convexHull ℝ _).closure

theorem orbitHull_nonempty (x : H) : (orbitHull U x).Nonempty :=
  ⟨U 1 x, subset_closure (subset_convexHull ℝ _ (Set.mem_range_self 1))⟩

theorem orbitHull_invariant (g : G) {x y : H} (hy : y ∈ orbitHull U x) : U g y ∈ orbitHull U x := by
  let C := convexHull ℝ (orbit U x)
  have hMap : (U g) '' C ⊆ C := by
    let F := (U g).toLinearMap.restrictScalars ℝ
    change F '' convexHull ℝ (orbit U x) ⊆ C
    rw [F.image_convexHull]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    apply subset_convexHull ℝ _
    refine ⟨g * j, ?_⟩
    exact congrArg (fun t : H →ₗᵢ[ℂ] H => t x) (map_mul U g j)
  exact (closure_mono hMap) (image_closure_subset_closure_image (U g).continuous ⟨y, hy, rfl⟩)

variable [CompleteSpace H]

theorem expectation_constant_on_hull (x : H) {y : H} (hy : y ∈ orbitHull U x) :
    expectation U y = expectation U x := by
  let T : Set H := {z | expectation U z = expectation U x}
  have htC : Convex ℝ T := (convex_singleton _).linear_preimage
    ((expectation U).toLinearMap.restrictScalars ℝ)
  have htClosed : IsClosed T := isClosed_eq (expectation U).continuous continuous_const
  have ht : orbit U x ⊆ T := by
    rintro _ ⟨g, rfl⟩
    exact expectation_absorbs U g x
  exact closure_minimal (convexHull_min ht htC) htClosed hy

theorem expectation_mem_orbitHull (x : H) : expectation U x ∈ orbitHull U x := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let C := orbitHull U x
  have hConv : Convex ℝ C := orbitHull_convex U x
  have hComplete : IsComplete C := isClosed_closure.isComplete
  obtain ⟨v, hv, hMin⟩ :=
    exists_norm_eq_iInf_of_complete_convex (orbitHull_nonempty U x) hComplete hConv (0 : H)
  have hFix (g : G) : U g v = v := by
    let w := U g v
    have hw : w ∈ C := orbitHull_invariant U g hv
    have hMin' : ‖(0 : H) - w‖ = ⨅ a : C, ‖(0 : H) - (a : H)‖ := by
      rw [zero_sub, norm_neg, (U g).norm_map, ← norm_neg v, ← zero_sub v]
      exact hMin
    have ha := ((norm_eq_iInf_iff_real_inner_le_zero hConv hv).1 hMin) w hw
    have hb := ((norm_eq_iInf_iff_real_inner_le_zero hConv hw).1 hMin') v hv
    simp only [zero_sub, inner_neg_left, neg_nonpos] at ha hb
    have hPlus : 0 ≤ ⟪v, w - v⟫_ℝ + ⟪w, v - w⟫_ℝ := add_nonneg ha hb
    have hEq : ⟪v, w - v⟫_ℝ + ⟪w, v - w⟫_ℝ = -⟪v - w, v - w⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [hEq, neg_nonneg] at hPlus
    have hz : ⟪v - w, v - w⟫_ℝ = 0 :=
      le_antisymm hPlus real_inner_self_nonneg
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm
  have h := expectation_constant_on_hull U x hv
  rw [expectation_eq_self U hFix] at h
  exact h ▸ hv

theorem expectation_in_invariant_convex (x : H) (C : Set H) (hx : x ∈ C)
    (hClosed : IsClosed C) (hConv : Convex ℝ C) (hStable : ∀ g y, y ∈ C → U g y ∈ C) :
    expectation U x ∈ C := by
  have ho : orbit U x ⊆ C := by
    rintro _ ⟨g, rfl⟩
    exact hStable g x hx
  exact closure_minimal (convexHull_min ho hConv) hClosed (expectation_mem_orbitHull U x)

end Papers.LowTotalDegree.BCSHalting.HilbertOrbitExpectation
