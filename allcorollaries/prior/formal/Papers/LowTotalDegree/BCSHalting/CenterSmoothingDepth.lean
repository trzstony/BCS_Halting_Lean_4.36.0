module
public import Papers.LowTotalDegree.BCSHalting.ALTProjectedSmoothing
public import Papers.LowTotalDegree.BCSHalting.ALTActualGapSmoothing
import Mathlib.Tactic

/-! Slow down the spectral diagonal so the accumulated center-compression
error also vanishes. The slowed diagonal retains every fixed stage test. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterSmoothingDepth
open Filter Finset
open scoped Topology

theorem exists_slow_depth (l : Filter ℕ) (d : ℕ → ℕ) (hd : Tendsto d l atTop)
    (e : ℕ → ℝ) (he₀ : ∀ i, 0 ≤ e i) (he : Tendsto e l (𝓝 0)) :
    ∃ s : ℕ → ℕ, Tendsto s l atTop ∧ (∀ i, s i ≤ d i) ∧
      Tendsto (fun i => (s i : ℝ) * e i) l (𝓝 0) := by
  classical
  let F (i : ℕ) : Finset ℕ := (range (d i + 1)).filter fun (j : ℕ) =>
    (j : ℝ) * e i ≤ 1 / ((j : ℝ) + 1)
  have hzero (i : ℕ) : 0 ∈ F i := by
    simp [F]
  let s (i : ℕ) : ℕ := (F i).max' ⟨0, hzero i⟩
  have hs (i : ℕ) : s i ∈ F i := max'_mem _ _
  have hsd (i : ℕ) : s i ≤ d i := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (hs i)).1)
  have hsinfty : Tendsto s l atTop := by
    apply tendsto_atTop.mpr
    intro j
    have hj : ∀ᶠ i in l, (j : ℝ) * e i < 1 / ((j : ℝ) + 1) := by
      have ht : Tendsto (fun i => (j : ℝ) * e i) l (𝓝 0) := by
        simpa only [mul_zero] using he.const_mul (j : ℝ)
      exact (tendsto_order.mp ht).2 _ (by positivity)
    filter_upwards [hd.eventually_ge_atTop j, hj] with i hi hj
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), hj.le⟩)
  refine ⟨s, hsinfty, hsd, ?_⟩
  have hReal : Tendsto (fun i => (s i : ℝ) + 1) l atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp hsinfty)
    simp
  have hup : Tendsto (fun i => 1 / ((s i : ℝ) + 1)) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hReal
  exact tendsto_const_nhds.squeeze hup (fun i => mul_nonneg (by positivity) (he₀ i))
    (fun i => (mem_filter.mp (hs i)).2)

end Papers.LowTotalDegree.BCSHalting.CenterSmoothingDepth
