module
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Upgrade pointwise-on-all-selections convergence to a single
vanishing uniform slack. This is the quantifier step in §6 smoothing. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformSmoothingSlack
open Filter Set
open scoped Topology

theorem exists_uniform (l : Filter ℕ) (V : ℕ → Type) [∀ i, Nonempty (V i)]
    (err : (i : ℕ) → V i → ℝ) (hn : ∀ i x, 0 ≤ err i x)
    (hBd : ∀ i, BddAbove (range (err i)))
    (h : ∀ x : (i : ℕ) → V i, Tendsto (fun i => err i (x i)) l (𝓝 0)) :
    ∃ β : ℕ → ℝ, Tendsto β l (𝓝 0) ∧
      (∀ i, 0 ≤ β i) ∧ ∀ i x, err i x ≤ β i := by
  classical
  let β (i : ℕ) := sSup (range (err i))
  have hle (i : ℕ) (x : V i) : err i x ≤ β i := le_csSup (hBd i) (mem_range_self x)
  have hβ (i : ℕ) : 0 ≤ β i := (hn i (Classical.choice (inferInstance : Nonempty (V i)))).trans
    (hle i _)
  refine ⟨β, tendsto_order.mpr ⟨?_, ?_⟩, hβ, hle⟩
  · intro c hc
    exact Eventually.of_forall fun i => hc.trans_le (hβ i)
  · intro c hc
    have hex (i : ℕ) : ∃ x : V i, c ≤ β i → c / 2 < err i x := by
      by_cases hi : c ≤ β i
      · obtain ⟨z, hz, hcz⟩ := exists_lt_of_lt_csSup
          (range_nonempty (err i)) (show c / 2 < β i by linarith)
        obtain ⟨x, rfl⟩ := hz
        exact ⟨x, fun _ => hcz⟩
      · exact ⟨Classical.choice inferInstance, fun hh => (hi hh).elim⟩
    choose x hx using hex
    filter_upwards [(tendsto_order.mp (h x)).2 (c / 2) (by positivity)] with i hi
    exact lt_of_not_ge (fun hb => (not_lt_of_ge hi.le) (hx i hb))

end Papers.LowTotalDegree.BCSHalting.UniformSmoothingSlack
