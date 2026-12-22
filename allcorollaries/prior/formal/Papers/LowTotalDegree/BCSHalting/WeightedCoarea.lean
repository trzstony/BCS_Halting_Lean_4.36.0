module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutBoundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Coarea for the actual weighted, nonuniform finite walk. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCoarea
open MeasureTheory Set
open scoped BigOperators
open WeightedCutBoundary
variable {X : Type} [Fintype X]

noncomputable def threshold (z : X → ℝ) (t : ℝ) (x : X) : Bool := decide (t ≤ z x)

noncomputable def edgeSlice (a b : ℝ) (z : X → ℝ) (x y : X) : Set ℝ :=
  Ioc (min (z x) (z y)) (max (z x) (z y)) ∩ Icc a b

omit [Fintype X] in
theorem threshold_ne (z : X → ℝ) (t : ℝ) (x y : X) :
    threshold z t x ≠ threshold z t y ↔
      t ∈ Ioc (min (z x) (z y)) (max (z x) (z y)) := by
  by_cases hx : t ≤ z x <;> by_cases hy : t ≤ z y
  · have hm := le_min hx hy
    simp [threshold, hx, hy, not_lt_of_ge hm]
  · have h := (lt_of_not_ge hy).trans_le hx
    simp [threshold, hx, hy, min_eq_right h.le, max_eq_left h.le, lt_of_not_ge hy]
  · have h := (lt_of_not_ge hx).trans_le hy
    simp [threshold, hx, hy, min_eq_left h.le, max_eq_right h.le, lt_of_not_ge hx]
  · have hm := max_lt (lt_of_not_ge hx) (lt_of_not_ge hy)
    simp [threshold, hx, hy, not_le_of_gt hm]

omit [Fintype X] in
theorem integral_edge (a b : ℝ) (z : X → ℝ) (x y : X) (w : ℝ) :
    (∫ t in Icc a b, if threshold z t x ≠ threshold z t y then w else 0) =
      volume.real (edgeSlice a b z x y) * w := by
  let I := Ioc (min (z x) (z y)) (max (z x) (z y))
  have he : (fun t => if threshold z t x ≠ threshold z t y then w else 0) =
      I.indicator (fun _ => w) := by
    funext t
    simp only [indicator_apply, threshold_ne, I]
  rw [he, integral_indicator_const _ measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc]
  rfl

omit [Fintype X] in
theorem integrable_edge (a b : ℝ) (z : X → ℝ) (x y : X) (w : ℝ) :
    IntegrableOn (fun t => if threshold z t x ≠ threshold z t y then w else 0)
      (Icc a b) := by
  let I := Ioc (min (z x) (z y)) (max (z x) (z y))
  have he : (fun t => if threshold z t x ≠ threshold z t y then w else 0) =
      I.indicator (fun _ => w) := by
    funext t
    simp only [indicator_apply, threshold_ne, I]
  rw [he, IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (ne_of_lt (lt_of_le_of_lt
    (Measure.restrict_le_self I) measure_Ioc_lt_top))

omit [Fintype X] in
theorem slice_weight_bound (a b : ℝ) (z : X → ℝ) (x y : X) (w : ℝ) (hw : 0 ≤ w) :
    volume.real (edgeSlice a b z x y) * w ≤
      if a ≤ max (z x) (z y) then w * |z x - z y| else 0 := by
  by_cases h : a ≤ max (z x) (z y)
  · rw [ite_eq_left h, mul_comm w]
    apply mul_le_mul_of_nonneg_right _ hw
    have hh := measureReal_mono (μ := volume)
      (inter_subset_left : edgeSlice a b z x y ⊆
        Ioc (min (z x) (z y)) (max (z x) (z y)))
      (ne_of_lt measure_Ioc_lt_top)
    rw [Real.volume_real_Ioc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm] at hh
    exact hh
  · rw [ite_eq_right h]
    have he : edgeSlice a b z x y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h (ht.2.1.trans ht.1.2)
    rw [he, measureReal_empty, zero_mul]

theorem integrated_symmetric_cut_le (a b : ℝ) (z : X → ℝ) (w : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) :
    (∫ t in Icc a b, symmetricCut w (threshold z t)) ≤
      ∑ x, ∑ y, if a ≤ max (z x) (z y) then w x y * |z x - z y| else 0 := by
  unfold symmetricCut
  rw [integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ fun y _ => integrable_edge a b z x y (w x y))]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ fun y _ => integrable_edge a b z x y (w x y)]
  exact Finset.sum_le_sum fun y _ => (integral_edge a b z x y (w x y)).trans_le
    (slice_weight_bound a b z x y (w x y) (hn x y))

end Papers.LowTotalDegree.BCSHalting.WeightedCoarea
