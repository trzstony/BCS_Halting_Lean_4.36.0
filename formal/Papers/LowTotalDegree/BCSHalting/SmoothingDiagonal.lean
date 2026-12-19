module
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Diagonal choice of the iteration depth, retaining every comparison
up to the selected depth with a single vanishing slack. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
open Filter
open scoped Topology

noncomputable def goodStage (E : ℕ → ℕ → ℕ → ℝ) (r : ℝ) (n m : ℕ) : Prop :=
  ∀ j k, 1 ≤ j → j ≤ k → k ≤ m → E n j k ≤ r ^ j + 1 / ((m : ℝ) + 1)

theorem exists_depth (l : Filter ℕ) (hl : Tendsto id l atTop)
    (E : ℕ → ℕ → ℕ → ℝ) (r : ℝ)
    (h : ∀ j k, 1 ≤ j → j ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, E n j k ≤ r ^ j + ε) :
    ∃ depth : ℕ → ℕ, Tendsto depth l atTop ∧
      (∀ n, depth n ≤ n) ∧ ∀ n, goodStage E r n (depth n) := by
  classical
  let bag (n : ℕ) := (Finset.range (n + 1)).filter (goodStage E r n)
  have hbag (n m : ℕ) : m ∈ bag n ↔ m ≤ n ∧ goodStage E r n m := by
    simp [bag]
  have h0 (n : ℕ) : 0 ∈ bag n := (hbag n 0).mpr ⟨Nat.zero_le _, by
    intro j k hj hjk hk
    omega⟩
  let depth n := (bag n).max' ⟨0, h0 n⟩
  have hmem n : depth n ∈ bag n := Finset.max'_mem _ _
  refine ⟨depth, tendsto_atTop.mpr ?_, fun n => ((hbag _ _).mp (hmem n)).1,
    fun n => ((hbag _ _).mp (hmem n)).2⟩
  intro m
  have hgood : ∀ᶠ n in l, goodStage E r n m := by
    have hv : ∀ᶠ n in l, ∀ j k : Fin (m + 1),
        1 ≤ (j : ℕ) → j ≤ k → E n j k ≤ r ^ (j : ℕ) + 1 / ((m : ℝ) + 1) := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro k
      by_cases hj : 1 ≤ (j : ℕ)
      · by_cases hjk : j ≤ k
        · exact (h j k hj hjk _ (by positivity)).mono (fun _ hh _ _ => hh)
        · simp [hjk]
      · simp [hj]
    filter_upwards [hv] with n hn
    intro j k hj hjk hk
    exact hn ⟨j, by omega⟩ ⟨k, by omega⟩ hj hjk
  filter_upwards [tendsto_atTop.mp hl m, hgood] with n hn hg
  exact Finset.le_max' _ _ ((hbag n m).mpr ⟨hn, hg⟩)

end Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
