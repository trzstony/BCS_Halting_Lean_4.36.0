module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! Passing a monotone trace budget to a metric limit. This is the
geometric convergence step for the canonical one-sided spectral sign. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSoftConvergence

open Filter
open scoped Topology

theorem cauchy_of_monotone_trace_gap {H : Type*} [PseudoMetricSpace H]
    (x : ℕ → H) (μ : ℕ → ℝ) (hMono : Antitone μ) (hBound : BddBelow (Set.range μ))
    (hGap : ∀ n m, n ≤ m → dist (x n) (x m) ^ 2 ≤ 2 * (μ n - μ m)) :
    CauchySeq x := by
  have hT := tendsto_atTop_ciInf hMono hBound
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hε' : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT (ε ^ 2 / 4) hε'
  refine ⟨N, fun n hn m hm => ?_⟩
  have hMass : ∀ k ≥ N, |μ k - ⨅ i, μ i| < ε ^ 2 / 4 := by
    intro k hk
    simpa only [Real.dist_eq] using hN k hk
  have hOrdered (u v : ℕ) (hu : N ≤ u) (hv : N ≤ v) (huv : u ≤ v) :
      dist (x u) (x v) < ε := by
    have hu' := (abs_lt.mp (hMass u hu)).2
    have hv' := (abs_lt.mp (hMass v hv)).1
    have hd : dist (x u) (x v) ^ 2 < ε ^ 2 := by linarith only [hGap u v huv, hu', hv']
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp hd
  rcases le_total n m with hnm | hmn
  · exact hOrdered n m hn hm hnm
  · rw [dist_comm]
    exact hOrdered m n hm hn hmn

theorem double_budget_tends_zero (μ : ℕ → ℝ) (hMono : Antitone μ)
    (hBound : BddBelow (Set.range μ)) :
    Tendsto (fun n : ℕ => 2 * (μ n - μ (2 * n))) atTop (𝓝 0) := by
  have hT := tendsto_atTop_ciInf hMono hBound
  have hD : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  simpa only [sub_self, mul_zero, Function.comp_apply] using
    tendsto_const_nhds.mul (hT.sub (hT.comp hD)) (a := 2)

end Papers.LowTotalDegree.BCSHalting.CenterSoftConvergence
