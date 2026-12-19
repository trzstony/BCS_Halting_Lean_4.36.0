module
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! A uniform orbit displacement bounds distance to the fixed space. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BoundedOrbit
open Set
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem fixed_near (U : G →* (H ≃ₗᵢ[ℝ] H)) (v : H) (R : ℝ)
    (hbound : ∀ g, ‖U g v - v‖ ≤ R) :
    ∃ w : H, (∀ g, U g w = w) ∧ ‖v - w‖ ≤ R := by
  let S := range (fun g : G => U g v)
  let C := closure (convexHull ℝ S)
  have hconv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hS : S ⊆ C := (subset_convexHull ℝ S).trans subset_closure
  have hball : C ⊆ Metric.closedBall v R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall v R)
    rintro _ ⟨g,rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hbound g
  have hstable (g : G) : MapsTo (U g) C C := by
    have hpre : Convex ℝ ((U g) ⁻¹' C) :=
      hconv.is_linear_preimage (U g).toLinearEquiv.toLinearMap.isLinear
    have hSpre : S ⊆ (U g) ⁻¹' C := by
      rintro _ ⟨a,rfl⟩
      change U g (U a v) ∈ C
      rw [← show U (g * a) v = U g (U a v) by rw [map_mul]; rfl]
      exact hS (mem_range_self (g * a))
    exact closure_minimal (convexHull_min hSpre hpre)
      (isClosed_closure.preimage (U g).continuous)
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show C.Nonempty from ⟨_, hS (mem_range_self (1 : G))⟩)
    (show IsComplete C from isClosed_closure.isComplete) hconv (0 : H)
  refine ⟨w, ?_, ?_⟩
  · intro g
    have hnorm : ‖U g w‖ = ‖w‖ := (U g).norm_map w
    have hUg := hstable g hw
    have hmid : (1/2 : ℝ) • (w + U g w) ∈ C := by
      rw [smul_add]
      exact hconv hw hUg (by norm_num) (by norm_num) (by norm_num)
    have hle : ‖w‖ ≤ ‖(1/2 : ℝ) • (w + U g w)‖ := by
      have hh := ciInf_le (show BddBelow (range (fun y : C => ‖(0 : H) - (y : H)‖)) from
        ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩)
        (⟨_, hmid⟩ : C)
      rw [← hmin] at hh
      simpa only [zero_sub, norm_neg] using hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))] at hle
    apply (eq_of_norm_eq_of_norm_add_eq hnorm.symm ?_).symm
    rw [hnorm]
    linarith [norm_add_le w (U g w)]
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hball hw

end Papers.LowTotalDegree.BCSHalting.BoundedOrbit
