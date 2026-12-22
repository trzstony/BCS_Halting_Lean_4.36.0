module

public import Papers.LowTotalDegree.BCSHalting.UniformWordMatrix
public import Papers.LowTotalDegree.BCSHalting.PrecisionListBudget
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Asymptotic consequence of the finite worst-word bound, with no growth
restriction on the variable-size lists or partitions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.UniformWordConvergence

open Filter Topology PrecisionListBudget

theorem vanishes (err boundary : ℕ → ℝ) (N L : ℕ → ℕ) (C : ℝ)
    (hb : Tendsto boundary atTop (𝓝 0))
    (herr : ∀ i, 0 ≤ err i) (hL : ∀ i, L i ≤ N i)
    (h : ∀ i, err i ≤ C * boundary i +
      (L i : ℝ) * Real.sqrt (slack (i + 1) (N i) : ℝ)) :
    Tendsto err atTop (𝓝 0) := by
  have hinv : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1 : ℕ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hs : Tendsto (fun i => C * boundary i + 1 / ((i + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hb).add hinv
  refine squeeze_zero herr (fun i => (h i).trans ?_) hs
  have hh := sqrt_slack_budget (Nat.zero_lt_succ i) (hL i)
  linarith only [hh]

end Papers.LowTotalDegree.BCSHalting.UniformWordConvergence
