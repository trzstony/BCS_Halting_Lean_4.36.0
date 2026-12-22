module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! The exact Cauchy-iteration and arbitrary-sign case split of §7's
sign correction lemma. The main probabilistic one-step inequality is
an explicit premise here. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.SignCorrectionIteration

open Filter
open scoped Topology

/-- The manuscript's defect contraction after conditional majority. -/
noncomputable def rate : ℝ := 3600 * (1 / 10000) ^ 2

theorem rate_nonneg : 0 ≤ rate := by norm_num [rate]

theorem rate_lt_one : rate < 1 := by norm_num [rate]

/-- On a complete defect space, the one-step quantitative correction
yields a genuine exact codeword within three times the initial defect. -/
theorem exact_of_one_step {S : Type*} [PseudoMetricSpace S] [CompleteSpace S]
    (ρ : S → ℝ) (hContinuous : Continuous ρ) (hNonneg : ∀ u, 0 ≤ ρ u)
    (hStep : ∀ u, ρ u ≤ 1 / 100 → ∃ v, dist u v ≤ 2 * ρ u ∧ ρ v ≤ rate * ρ u)
    (u : S) (hu : ρ u ≤ 1 / 100) : ∃ c, ρ c = 0 ∧ dist u c ≤ 3 * ρ u := by
  let D := {v : S // ρ v ≤ 1 / 100}
  have hNext (x : D) : ∃ y : D, dist x.val y.val ≤ 2 * ρ x.val ∧
      ρ y.val ≤ rate * ρ x.val := by
    obtain ⟨y, hDist, hDefect⟩ := hStep x.val x.prop
    have hy : ρ y ≤ 1 / 100 := hDefect.trans
      ((mul_le_of_le_one_left (hNonneg x.val) rate_lt_one.le).trans x.prop)
    exact ⟨⟨y, hy⟩, hDist, hDefect⟩
  choose next hDistance hDefect using hNext
  let seq : ℕ → D := Nat.rec ⟨u, hu⟩ (fun _ x => next x)
  have hseq (n : ℕ) : (seq (n + 1)) = next (seq n) := rfl
  have hDecay (n : ℕ) : ρ (seq n).val ≤ ρ u * rate ^ n := by
    induction n with
    | zero => simp [seq]
    | succ n hn =>
      rw [hseq n]
      calc
        ρ (next (seq n)).val ≤ rate * ρ (seq n).val := hDefect (seq n)
        _ ≤ rate * (ρ u * rate ^ n) := mul_le_mul_of_nonneg_left hn rate_nonneg
        _ = ρ u * rate ^ (n + 1) := by rw [pow_succ]; ring
  have hDistance' (n : ℕ) : dist (seq n).val (seq (n + 1)).val ≤ 2 * ρ u * rate ^ n := by
    rw [hseq n]
    calc
      dist (seq n).val (next (seq n)).val ≤ 2 * ρ (seq n).val := hDistance (seq n)
      _ ≤ 2 * (ρ u * rate ^ n) := mul_le_mul_of_nonneg_left (hDecay n) (by norm_num)
      _ = _ := by ring
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric rate (2 * ρ u) rate_lt_one hDistance')
  have hlim : Tendsto (fun n : ℕ => ρ u * rate ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ρ u)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one rate_nonneg rate_lt_one)
  have hZero : ρ c ≤ 0 :=
    le_of_tendsto_of_tendsto' ((hContinuous.tendsto c).comp hc) hlim hDecay
  refine ⟨c, le_antisymm hZero (hNonneg c), ?_⟩
  calc
    dist u c ≤ 2 * ρ u / (1 - rate) :=
      dist_le_of_le_geometric_of_tendsto₀ rate (2 * ρ u) rate_lt_one hDistance' hc
    _ ≤ 3 * ρ u := by
      apply (div_le_iff₀ (sub_pos.mpr rate_lt_one)).mpr
      have h := hNonneg u
      norm_num [rate]
      linarith

/-- After rounding to an invariant sign, the sharp small-defect bound
and the constant-codeword fallback give a uniform correction estimate
for arbitrary signs. `α` can be supplied by the Kazhdan estimate. -/
theorem arbitrary_of_invariant {S : Type*} [PseudoMetricSpace S]
    (η ρ : S → ℝ) (α : ℝ) (zeroCode : S)
    (hZeroCode : η zeroCode = 0 ∧ ρ zeroCode = 0)
    (hNonneg : ∀ x, 0 ≤ ρ x)
    (hDiam : ∀ x y : S, dist x y ≤ 1)
    (hProject : ∀ x, ∃ y, η y = 0 ∧ dist x y ≤ α * η x ∧
      ρ y ≤ ρ x + 3 * dist x y)
    (hCorrect : ∀ y, η y = 0 → ρ y ≤ 1 / 100 →
      ∃ c, η c = 0 ∧ ρ c = 0 ∧ dist y c ≤ 3 * ρ y)
    (x : S) : ∃ c, η c = 0 ∧ ρ c = 0 ∧ dist x c ≤ 100 * ρ x + 301 * (α * η x) := by
  obtain ⟨y, hInv, hNear, hRho⟩ := hProject x
  have hMid : ∃ c, η c = 0 ∧ ρ c = 0 ∧ dist y c ≤ 100 * ρ y := by
    by_cases hy : ρ y ≤ 1 / 100
    · obtain ⟨c, hη, hρ, hc⟩ := hCorrect y hInv hy
      exact ⟨c, hη, hρ, hc.trans (by linarith [hNonneg y])⟩
    · exact ⟨zeroCode, hZeroCode.1, hZeroCode.2, (hDiam y zeroCode).trans (by linarith)⟩
  obtain ⟨c, hcη, hcρ, hc⟩ := hMid
  exact ⟨c, hcη, hcρ, (dist_triangle x y c).trans (by linarith)⟩

end Papers.LowTotalDegree.BCSHalting.SignCorrectionIteration
