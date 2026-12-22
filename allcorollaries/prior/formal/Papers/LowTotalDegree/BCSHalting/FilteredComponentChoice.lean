module
public import Papers.LowTotalDegree.BCSHalting.DetectingComponent
import Mathlib.Tactic

/-! Choice of one nonexceptional detecting block along the precision
filter, where all weighted local errors can be packed into one cost. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FilteredComponentChoice
open scoped BigOperators Topology
open Filter WeightedCutGreedy DetectingComponent

theorem choose_component (l : Filter ℕ) (Y : ℕ → Type)
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (μ d err : (i : ℕ) → Y i → ℝ) (exceptional : (i : ℕ) → Finset (Y i))
    (hn : ∀ i y, 0 ≤ μ i y) (hsum : ∀ i, ∑ y, μ i y = 1)
    (hd : ∀ i y, d i y ≤ 4) (he : ∀ i y, 0 ≤ err i y)
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ l (𝓝 0))
    (hdet : ∀ᶠ i in l, 1 / 4 - ζ i ≤ ∑ y, μ i y * d i y)
    (hE : Tendsto (fun i => mass (μ i) (exceptional i)) l (𝓝 0))
    (hmean : Tendsto (fun i => ∑ y, μ i y * err i y) l (𝓝 0)) :
    ∃ y : (i : ℕ) → Y i,
      (∀ᶠ i in l, y i ∉ exceptional i ∧ 1 / 8 ≤ d i (y i)) ∧
      Tendsto (fun i => err i (y i)) l (𝓝 0) := by
  classical
  have hζb := (tendsto_order.mp hζ).2 (1 / 64) (by norm_num)
  have hEb := (tendsto_order.mp hE).2 (1 / 128) (by norm_num)
  let P (i : ℕ) := ∃ y ∉ exceptional i, 1 / 8 ≤ d i y ∧
    err i y ≤ 64 * ∑ t, μ i t * err i t
  have hP : ∀ᶠ i in l, P i := by
    filter_upwards [hζb, hEb, hdet] with i h₁ h₂ h₃
    exact detecting_component (μ i) (d i) (err i) (hn i) (hsum i)
      (hd i) (he i) (ζ i) h₁.le h₃ (exceptional i) h₂.le
  let y (i : ℕ) : Y i := if hi : P i then Classical.choose hi else Classical.choice inferInstance
  have hh : ∀ᶠ i in l, y i ∉ exceptional i ∧ 1 / 8 ≤ d i (y i) ∧
      err i (y i) ≤ 64 * ∑ t, μ i t * err i t := by
    filter_upwards [hP] with i hi
    simpa only [y, dite_eq_left hi] using Classical.choose_spec hi
  refine ⟨y, hh.mono (fun _ h => ⟨h.1, h.2.1⟩), ?_⟩
  have h64 : Tendsto (fun i => 64 * ∑ t, μ i t * err i t) l (𝓝 0) := by
    simpa only [mul_zero] using hmean.const_mul (64 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
    (Eventually.of_forall fun i => he i (y i)) (hh.mono fun _ h => h.2.2)

end Papers.LowTotalDegree.BCSHalting.FilteredComponentChoice
