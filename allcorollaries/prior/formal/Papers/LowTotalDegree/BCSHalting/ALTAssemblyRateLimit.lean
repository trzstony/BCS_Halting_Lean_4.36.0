module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The exact uniform zero-error limit in the ALT reconstruction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAssemblyUniformRate

open Filter
open scoped Topology

def rate (ρ : ℝ) : ℝ :=
  Real.sqrt (128 * ρ ^ 2) + 113 * Real.sqrt ρ + Real.sqrt (64 * ρ ^ 2 + 3 * ρ)

@[simp] theorem rate_zero : rate 0 = 0 := by simp [rate]

theorem rate_nonneg (ρ : ℝ) : 0 ≤ rate ρ :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)

theorem rate_continuous : Continuous rate := by
  unfold rate
  fun_prop

theorem rate_tendsto_zero {I : Type} {l : Filter I} {ρ : I → ℝ}
    (hρ : Tendsto ρ l (𝓝 0)) : Tendsto (fun i => rate (ρ i)) l (𝓝 0) := by
  simpa only [Function.comp_def, rate_zero] using rate_continuous.continuousAt.tendsto.comp hρ

/-- The eventual bound controls every test at once, even for varying test types. -/
theorem eventually_uniform_lt {I : Type} {l : Filter I} {Tests : I → Type}
    {ρ : I → ℝ} (hρ : Tendsto ρ l (𝓝 0)) (err : (i : I) → Tests i → ℝ)
    (herr : ∀ᶠ i in l, ∀ t, err i t ≤ rate (ρ i))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ t, err i t < ε := by
  have hsmall : ∀ᶠ i in l, rate (ρ i) < ε :=
    (rate_tendsto_zero hρ).eventually (gt_mem_nhds hε)
  filter_upwards [herr, hsmall] with i hi hs
  exact fun t => (hi t).trans_lt hs

end Papers.LowTotalDegree.BCSHalting.ALTAssemblyUniformRate
