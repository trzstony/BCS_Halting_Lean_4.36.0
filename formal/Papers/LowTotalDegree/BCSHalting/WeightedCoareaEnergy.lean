module
public import Papers.LowTotalDegree.BCSHalting.WeightedCoarea
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Weighted estimates for middle-third coarea. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
open MeasureTheory Set
open scoped BigOperators
open WeightedCutBoundary WeightedCoarea
variable {X : Type} [Fintype X]

noncomputable def energy (w : X → X → ℝ) (z : X → ℝ) : ℝ :=
  (∑ x, ∑ y, w x y * (z x - z y)^2) / 2

theorem energy_nonneg (w : X → X → ℝ) (z : X → ℝ) (hn : ∀ x y, 0 ≤ w x y) :
    0 ≤ energy w z :=
  div_nonneg (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hn x y) (sq_nonneg _)) (by norm_num)

theorem active_weight_bound (w : X → X → ℝ) (z μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hz : ∀ x, 0 ≤ z x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x) :
    (∑ x, ∑ y, if (1/3 : ℝ) ≤ max (z x) (z y) then w x y else 0)
      ≤ 6 * ∑ x, μ x * z x := by
  have hpoint (x y : X) :
      (if (1/3 : ℝ) ≤ max (z x) (z y) then w x y else 0)
        ≤ 3 * (z x * w x y + z y * w x y) := by
    split
    · rename_i hh
      rcases le_max_iff.mp hh with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (hn x y), mul_nonneg (hz y) (hn x y)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (hn x y), mul_nonneg (hz x) (hn x y)]
    · exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (hz x) (hn x y))
        (mul_nonneg (hz y) (hn x y)))
  have hle := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpoint x y))
  have htot : (∑ x, ∑ y, z x * w x y) = ∑ x, μ x * z x := by
    simp_rw [← Finset.mul_sum, hrow, mul_comm]
  have hswap : (∑ x, ∑ y, z y * w x y) = ∑ x, ∑ y, z x * w x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hs y x]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hle
  rw [hswap, htot] at hle
  simp_rw [hrow] at hle
  simp_rw [mul_comm (z _) (μ _)] at hle
  linarith

theorem weighted_cauchy (w : X → X → ℝ) (z : X → ℝ) (hn : ∀ x y, 0 ≤ w x y) :
    (∑ x, ∑ y, if (1/3 : ℝ) ≤ max (z x) (z y) then w x y * |z x-z y| else 0) ≤
      Real.sqrt (∑ x, ∑ y, if (1/3 : ℝ) ≤ max (z x) (z y) then w x y else 0) *
      Real.sqrt (2 * energy w z) := by
  let f (p : X × X) : ℝ := if (1/3 : ℝ) ≤ max (z p.1) (z p.2) then w p.1 p.2 else 0
  let g (p : X × X) : ℝ := w p.1 p.2 * (z p.1 - z p.2)^2
  have hf (p : X × X) : 0 ≤ f p := by unfold f; split <;> simp [hn]
  have hg (p : X × X) : 0 ≤ g p := mul_nonneg (hn _ _) (sq_nonneg _)
  have hpoint (p : X × X) :
      Real.sqrt (f p) * Real.sqrt (g p) =
        if (1/3 : ℝ) ≤ max (z p.1) (z p.2) then w p.1 p.2 * |z p.1-z p.2| else 0 := by
    unfold f g
    split
    · rw [Real.sqrt_mul (hn _ _), ← mul_assoc, Real.mul_self_sqrt (hn _ _), Real.sqrt_sq_eq_abs]
    · rw [Real.sqrt_zero, zero_mul]
  have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  simp_rw [hpoint, Fintype.sum_prod_type] at hh
  have henergy : 2 * energy w z = ∑ x, ∑ y, w x y * (z x - z y)^2 := by
    unfold energy
    ring
  rw [henergy]
  exact hh

theorem integrated_boundary_bound (w : X → X → ℝ) (z μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hz : ∀ x, 0 ≤ z x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x)
    (M : ℝ) (hM : ∑ x, μ x * z x = M) (hm : 0 ≤ M) :
    (∫ t in Icc (1/3 : ℝ) (2/3), boundary w (threshold z t)) ≤
      Real.sqrt (3 * M * energy w z) := by
  have hactive := active_weight_bound w z μ hn hz hs hrow
  rw [hM] at hactive
  have h := (integrated_symmetric_cut_le (1/3) (2/3) z w hn).trans
    (weighted_cauchy w z hn)
  simp_rw [symmetricCut_eq w hs, integral_const_mul] at h
  have he := energy_nonneg w z hn
  have hprod := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hactive)
    (Real.sqrt_nonneg (2 * energy w z))
  have hscale : Real.sqrt (6 * M) * Real.sqrt (2 * energy w z) =
      2 * Real.sqrt (3 * M * energy w z) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 * M)]
    have hh : 6 * M * (2 * energy w z) = 4 * (3 * M * energy w z) := by ring
    rw [hh, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    norm_num
  linarith [h.trans hprod, hscale]

end Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
