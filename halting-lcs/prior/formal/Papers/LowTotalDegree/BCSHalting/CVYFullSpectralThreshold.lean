module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralThresholdLaw
import Mathlib.Tactic

/-! The shared finite CVY threshold law, its exact first moment, and its
oriented cross-cut marginal. The extra zero coordinate recovers the first
moment directly from the already verified interval-law pair formula. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralThreshold

open Finset BaseSpectralLayer ALTSpectralThresholdLaw

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Sample (I : Type) := Finset (Option (Option I))

def cutBit (S : Sample I) (i : I) : ℝ := bit S (some (some i))

structure ThresholdLaw (q : I → ℝ) where
  mass : Sample I → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : ∑ S, mass S = 1
  marginal : ∀ i, ∑ S, mass S * cutBit S i = q i
  realized : ∀ S, 0 < mass S → ∃ s, 0 < s ∧ s ≤ 1 ∧
    ∀ i, some (some i) ∈ S ↔ s ≤ q i

omit [Fintype I] [DecidableEq I] in
theorem clipped_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clipped 0 1 x = x := by
  rw [clipped, sub_zero, sub_zero, min_eq_right h₁, max_eq_right h₀]

theorem exists_thresholdLaw (q : I → ℝ) (h₀ : ∀ i, 0 ≤ q i) (h₁ : ∀ i, q i ≤ 1) :
    Nonempty (ThresholdLaw q) := by
  let v : Option I → ℝ := fun i => i.elim 0 q
  obtain ⟨L⟩ := exists_intervalLaw 0 1 zero_lt_one v
  refine ⟨⟨L.mass, L.nonneg, by simpa only [sub_zero] using L.total, ?_, ?_⟩⟩
  · intro i
    have hPair := L.pair (some i) none
    change (∑ S, L.mass S * |cutBit S i - bit S (some none)|) =
      |clipped 0 1 (q i) - clipped 0 1 0| at hPair
    rw [clipped_unit (h₀ i) (h₁ i), clipped_unit le_rfl zero_le_one, sub_zero,
      abs_of_nonneg (h₀ i)] at hPair
    rw [← hPair]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hz : L.mass S = 0
    · rw [hz, zero_mul, zero_mul]
    · obtain ⟨t, ht, -, hT⟩ := L.realized S (lt_of_le_of_ne (L.nonneg S) (Ne.symm hz))
      have hn : some none ∉ S := fun hh => (not_le_of_gt ht) ((hT none).mp hh)
      rw [bit, ite_eq_right hn, sub_zero, abs_of_nonneg (show 0 ≤ cutBit S i from bit_nonneg _ _)]
  · intro S hS
    obtain ⟨t, ht, hT, hCut⟩ := L.realized S hS
    exact ⟨t, ht, hT, fun i => hCut (some i)⟩

theorem ThresholdLaw.nested {q : I → ℝ} (L : ThresholdLaw q) {S : Sample I}
    (hS : 0 < L.mass S) {i j : I} (hij : q i ≤ q j) :
    some (some i) ∈ S → some (some j) ∈ S := by
  obtain ⟨t, -, -, ht⟩ := L.realized S hS
  exact fun hi => (ht j).2 (((ht i).1 hi).trans hij)

/-- Probability of being below the cut in row `i` and above it in column `j`. -/
theorem ThresholdLaw.cross {q : I → ℝ} (L : ThresholdLaw q) (i j : I) :
    (∑ S, L.mass S * ((1 - cutBit S i) * cutBit S j)) = max (q j - q i) 0 := by
  by_cases hij : q i ≤ q j
  · rw [max_eq_left (sub_nonneg.mpr hij), ← L.marginal j, ← L.marginal i,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [← mul_sub]
    by_cases hz : L.mass S = 0
    · rw [hz, zero_mul, zero_mul]
    · congr 1
      by_cases hi : some (some i) ∈ S
      · have hj := L.nested (lt_of_le_of_ne (L.nonneg S) (Ne.symm hz)) hij hi
        simp [cutBit, bit, hi, hj]
      · simp [cutBit, bit, hi]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hij))]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hz : L.mass S = 0
    · rw [hz, zero_mul]
    · by_cases hj : some (some j) ∈ S
      · have hi := L.nested (lt_of_le_of_ne (L.nonneg S) (Ne.symm hz))
          (le_of_not_ge hij) hj
        simp [cutBit, bit, hi, hj]
      · simp [cutBit, bit, hj]

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralThreshold
