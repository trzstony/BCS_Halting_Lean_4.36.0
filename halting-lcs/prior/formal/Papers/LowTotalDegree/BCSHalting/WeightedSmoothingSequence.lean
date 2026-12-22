module

public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
import Mathlib.Tactic

/-! Generic weighted finite partitions from the two ultraproduct smoothing controls. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedSmoothingSequence

open Filter Finset WeightedSmoothingPartition WeightedCutGlobal WeightedCutBoundary
open WeightedCutGreedy WeightedCutHilbert WeightedCutIteration WeightedCoareaEnergy
open scoped Topology BigOperators

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem boundary_le_mass (w : Y → Y → ℝ) (μ : Y → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hrow : ∀ x, ∑ y, w x y = μ x) (F : Finset Y) :
    boundary w (cutBits F) ≤ mass μ F := by
  calc
    boundary w (cutBits F) ≤ ∑ i, if i ∈ F then μ i else 0 := by
      unfold boundary
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ F
      · simp only [cutBits, hi, decide_true, true_and, ite_true]
        rw [← hrow i]
        exact sum_le_sum fun j _ => by split <;> first | rfl | exact hn i j
      · simp [cutBits, hi]
    _ = mass μ F := by simp [mass]

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem partition_sequence (l : Filter ℕ) (hl : Tendsto id l atTop)
    (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (hn : ∀ i x y, 0 ≤ w i x y) (hμ : ∀ i x, 0 ≤ μ i x)
    (hs : ∀ i x y, w i x y = w i y x) (hrow : ∀ i x, ∑ y, w i x y = μ i x)
    (hprob : ∀ i, ∑ x, μ i x = 1)
    {κ : ℝ} (hκ : 0 < κ) (β : ℕ → ℝ)
    (hβ : Tendsto β l (𝓝 0)) (hβ₀ : ∀ i, 0 ≤ β i)
    (smooth : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (hp : ∀ i (f : X i → ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ smooth i f x)
    (hm : ∀ i (f : X i → ℝ), ∑ x, μ i x * smooth i f x = ∑ x, μ i x * f x)
    (hnear : ∀ i (f : X i → ℝ), (∀ j, |f j| ≤ 1) →
      ‖measureVector (μ i) (f - smooth i f)‖ ≤
        ‖(Real.sqrt κ)⁻¹ • energyVector (w i) f‖ + β i)
    (hsmall : ∀ i (f : X i → ℝ), (∀ j, |f j| ≤ 1) →
      ‖energyVector (w i) (smooth i f)‖ ^ 2 ≤ β i ^ 2) :
    ∃ (R : ∀ i, Finset (X i)) (blocks : ∀ i, List (Finset (X i)))
      (label : ∀ i, X i → Option (Fin (blocks i).length)),
      Tendsto (fun i => mass (μ i) (R i)) l (𝓝 0) ∧
      (∀ i x, label i x = none ↔ x ∈ R i) ∧
      (∀ i x j, label i x = some j ↔ x ∈ (blocks i).get j) ∧
      (∀ i j, Expands (μ i) (fun F => boundary (w i) (cutBits F))
        (κ / 64) ((blocks i).get j)) ∧
      Tendsto (fun i => ∑ j,
        boundary (w i) (fun x => decide (label i x = j))) l (𝓝 0) := by
  classical
  let α (i : ℕ) := 8 * Real.sqrt (β i) + 1 / (i + 1 : ℝ)
  have hα (i : ℕ) : 0 < α i := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hα₀ : Tendsto α l (𝓝 0) := by
    have hs : Tendsto (fun i => 8 * Real.sqrt (β i)) l (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using hβ.sqrt.const_mul 8
    have hg : Tendsto (fun i : ℕ => (i + 1 : ℝ)) l atTop := by
      apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.comp hl)
      simp
    have hi := tendsto_inv_atTop_zero.comp hg
    simpa only [α, Function.comp_def, ← one_div, add_zero] using hs.add hi
  have hsquare (i : ℕ) : 64 * β i ≤ α i ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * Real.sqrt (β i))
      (show 8 * Real.sqrt (β i) ≤ α i from le_add_of_nonneg_right (by positivity)) 2
    rwa [mul_pow, Real.sq_sqrt (hβ₀ i), show (8 : ℝ) ^ 2 = 64 by norm_num] at hh
  have h := fun i => exists_partition (w i) (μ i) (hn i) (hμ i) (hs i) (hrow i)
    (α i) κ (β i) (hα i) hκ (hβ₀ i) (smooth i) (hp i) (hm i) (hnear i) (hsmall i)
  choose R blocks label hR hnone hsome hex hbd using h
  have hR₀ : Tendsto (fun i => mass (μ i) (R i)) l (𝓝 0) := by
    have hUp : Tendsto (fun i => κ * β i * α i / 64 + 36 * β i / 64) l (𝓝 0) := by
      simpa only [mul_zero, zero_mul, zero_div, add_zero] using
        (((hβ.const_mul κ).mul hα₀).div_const 64).add ((hβ.const_mul 36).div_const 64)
    apply tendsto_const_nhds.squeeze hUp
      (fun i => sum_nonneg fun j _ => hμ i j)
    intro i
    refine (hR i).trans (add_le_add ?_ ?_)
    · apply (div_le_iff₀ (hα i)).mpr
      have hm := mul_le_mul_of_nonneg_left (hsquare i) (mul_nonneg hκ.le (hβ₀ i))
      linear_combination hm / 64
    · apply (div_le_iff₀ (sq_pos_of_pos (hα i))).mpr
      have hc : 0 ≤ 36 * β i / 64 :=
        div_nonneg (mul_nonneg (by norm_num) (hβ₀ i)) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (hsquare i) hc
      linear_combination hm
  refine ⟨R, blocks, label, hR₀, hnone, hsome, hex, ?_⟩
  have hLim := (hR₀.const_mul 2).add ((hα₀.const_mul 32).div_const 7)
  simp only [mul_zero, zero_div, add_zero] at hLim
  apply tendsto_const_nhds.squeeze hLim
  · intro i
    exact sum_nonneg fun j _ => sum_nonneg fun x _ => sum_nonneg fun y _ =>
      ite_nonneg (hn i x y) le_rfl
  · intro i
    have hmass : mass (μ i) (univ \ R i) ≤ 1 := by
      rw [← hprob i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hμ i j
    exact (hbd i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (boundary_le_mass (w i) (μ i) (hn i) (hrow i) (R i))
        (by norm_num)) (mul_le_of_le_one_right (by positivity) hmass))

end Papers.LowTotalDegree.BCSHalting.WeightedSmoothingSequence
