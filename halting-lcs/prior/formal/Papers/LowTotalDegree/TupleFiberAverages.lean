module

public import Papers.LowTotalDegree.TuplePrivateSeeds
public import Papers.LowTotalDegree.TupleSeedVariance
import Mathlib.Tactic

/-! Exact disintegration of the uniform original seed by a player's visible
question, and exchangeability of the two independent draws within each fiber. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset DiagonalSampling

variable {U X : Type} [Fintype U]

theorem mem_seedFiber_iff (L : U → X) (x : X) (u : U) :
    u ∈ seedFiber L x ↔ L u = x := by
  classical
  simp [seedFiber]

/-- Exact disintegration without a nonempty-fiber assumption: unsupported questions
have zero weight. Division by the total number of seeds comes after summing fibers. -/
theorem avg_seed_fibers [Fintype X] (L : U → X) (f : U → ℝ) :
    avg univ f = (∑ x, ((seedFiber L x).card : ℝ) * avg (seedFiber L x) f) / Fintype.card U := by
  classical
  unfold avg
  rw [card_univ]
  congr 1
  rw [← sum_fiberwise_of_maps_to (fun u (_ : u ∈ (univ : Finset U)) => mem_univ (L u)) f]
  refine sum_congr rfl fun x _ => ?_
  change (∑ u ∈ seedFiber L x, f u) = _
  by_cases h : (seedFiber L x).Nonempty
  · field_simp [(Nat.cast_ne_zero.mpr h.card_ne_zero : ((seedFiber L x).card : ℝ) ≠ 0)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem avg_fiber_subst (L : U → X) (x : X) (f : U → U → ℝ) :
    avg (seedFiber L x) (fun u => avg (seedFiber L (L u)) (f u)) =
      avg (seedFiber L x) (fun u => avg (seedFiber L x) (f u)) := by
  unfold avg
  congr 1
  refine sum_congr rfl fun u hu => ?_
  dsimp only
  rw [(mem_seedFiber_iff L x u).mp hu]

variable [Finite X]

/-- Under a uniform true seed and an independent uniformly resampled seed
with the same question, the two seeds are exchangeable. -/
theorem seed_pair_exchange (L : U → X) (f : U → U → ℝ) :
    avg univ (fun u => avg (seedFiber L (L u)) (f u)) =
      avg univ (fun u => avg (seedFiber L (L u)) (fun v => f v u)) := by
  let _ := Fintype.ofFinite X
  rw [avg_seed_fibers L, avg_seed_fibers L]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [avg_fiber_subst, avg_fiber_subst L x (fun u v => f v u), avg_swap]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The comparison vector can depend on the observed question, with the source
factor two after averaging over the true seed. -/
theorem seed_pair_variance_fixed (L : U → X) (p : U → E) (r : X → E) :
    avg univ (fun u => avg (seedFiber L (L u)) (fun v => ‖p u - p v‖ ^ 2)) ≤
      2 * avg univ (fun u => ‖p u - r (L u)‖ ^ 2) := by
  let _ := Fintype.ofFinite X
  rw [← avg_scale, avg_seed_fibers L, avg_seed_fibers L]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [avg_fiber_subst L x (fun u v => ‖p u - p v‖ ^ 2)]
  have he : avg (seedFiber L x) (fun u => 2 * ‖p u - r (L u)‖ ^ 2) =
      2 * avg (seedFiber L x) (fun u => ‖p u - r x‖ ^ 2) := by
    rw [avg_scale]
    unfold avg
    congr 2
    exact sum_congr rfl fun u hu => by
      dsimp only
      rw [(mem_seedFiber_iff L x u).mp hu]
  rw [he]
  by_cases h : (seedFiber L x).Nonempty
  · exact iid_fiber_variance h p (r x)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, avg]

/-- After decoding, the conditional reference can itself be the independently
resampled other player's vector. -/
theorem seed_pair_variance_independent (L : U → X) (p q : U → E) :
    avg univ (fun u => avg (seedFiber L (L u)) (fun v => ‖p u - p v‖ ^ 2)) ≤
      2 * avg univ (fun u => avg (seedFiber L (L u)) (fun v => ‖p u - q v‖ ^ 2)) := by
  let _ := Fintype.ofFinite X
  rw [← avg_scale, avg_seed_fibers L, avg_seed_fibers L]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [avg_fiber_subst L x (fun u v => ‖p u - p v‖ ^ 2), avg_scale,
    avg_fiber_subst L x (fun u v => ‖p u - q v‖ ^ 2)]
  by_cases h : (seedFiber L x).Nonempty
  · exact iid_fiber_independent_reference h h p q
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, avg]

end Papers.LowTotalDegree.Tuple
