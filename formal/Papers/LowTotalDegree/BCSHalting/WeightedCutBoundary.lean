module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite cut accounting for the weighted expanding partition in §6.
Every crossing edge is counted in the directed boundary, and no atom
uniformity assumption is needed. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutBoundary
open scoped BigOperators
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]

noncomputable def boundary (w : X → X → ℝ) (s : X → Bool) : ℝ :=
  ∑ x, ∑ y, if s x = true ∧ s y = false then w x y else 0

noncomputable def symmetricCut (w : X → X → ℝ) (s : X → Bool) : ℝ :=
  ∑ x, ∑ y, if s x ≠ s y then w x y else 0

theorem symmetricCut_eq (w : X → X → ℝ) (h : ∀ x y, w x y = w y x)
    (s : X → Bool) : symmetricCut w s = 2 * boundary w s := by
  have hswap :
      (∑ x, ∑ y, if s x = false ∧ s y = true then w x y else 0) = boundary w s := by
    unfold boundary
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [h y x, and_comm]
  calc
    symmetricCut w s = boundary w s +
        (∑ x, ∑ y, if s x = false ∧ s y = true then w x y else 0) := by
      unfold symmetricCut boundary
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      cases s x <;> cases s y <;> simp
    _ = 2 * boundary w s := by rw [hswap, two_mul]

theorem sum_boundaries_eq (w : X → X → ℝ) (label : X → J) :
    (∑ j, boundary w (fun x => decide (label x = j))) =
      ∑ x, ∑ y, if label x ≠ label y then w x y else 0 := by
  unfold boundary
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  classical
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  rw [Finset.sum_eq_single (label x)]
  · by_cases he : label x = label y
    · simp [he]
    · have he' : label y ≠ label x := Ne.symm he
      simp [he, he']
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- If every edge crossing two block labels is separated by at least
one of the cuts, the total outgoing block boundary is at most twice
the sum of their directed boundaries. -/
theorem partition_boundary_le {K : Type} [Fintype K] (w : X → X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (label : X → J) (cut : K → X → Bool)
    (hcover : ∀ x y, label x ≠ label y → ∃ k, cut k x ≠ cut k y) :
    (∑ j, boundary w (fun x => decide (label x = j))) ≤ 2 * ∑ k, boundary w (cut k) := by
  rw [sum_boundaries_eq, Finset.mul_sum]
  simp_rw [← symmetricCut_eq w hs, symmetricCut]
  have hreorder :
      (∑ k, ∑ x, ∑ y, if cut k x ≠ cut k y then w x y else 0) =
        ∑ x, ∑ y, ∑ k, if cut k x ≠ cut k y then w x y else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  rw [hreorder]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  have hnon (k : K) : 0 ≤ if cut k x ≠ cut k y then w x y else 0 := by split <;> simp [hn]
  by_cases h : label x = label y
  · rw [ite_eq_right (by simpa only [not_ne_iff] using h)]
    exact Finset.sum_nonneg (fun k _ => hnon k)
  · obtain ⟨k,hk⟩ := hcover x y h
    have hh := Finset.single_le_sum (f := fun k => if cut k x ≠ cut k y then w x y else 0)
        (fun k _ => hnon k) (Finset.mem_univ k)
    rw [ite_eq_left hk] at hh
    rwa [ite_eq_left h]


/-- The two cut estimates used for greedy partitioning: the majority
of (S) survives its replacement, and the replacement's minority
subsets are strictly below the minimum violating mass. -/
theorem replacement_mass (s B diff : ℝ) (hs : 0 < s)
    (hlo : s - diff ≤ B) (hhi : B ≤ s + diff) (hdiff : diff ≤ 9 * s / 16) :
    7 * s / 16 ≤ B ∧ B ≤ 25 * s / 16 ∧ B / 2 < s := by
  constructor
  · linarith
  constructor <;> linarith

/-- Sum of replacement cut budgets charged only once to each disjoint
greedy block. The exceptional cut is handled independently. -/
theorem greedy_budget {K : Type} [Fintype K] (mass source cost : K → ℝ)
    (α R : ℝ) (hα : 0 ≤ α) (hmass : ∑ k, mass k ≤ 1)
    (hlower : ∀ k, 7 * source k / 16 ≤ mass k)
    (hcost : ∀ k, cost k ≤ α * source k) (exc : ℝ) (hexc : exc ≤ R) :
    2 * exc + 2 * (∑ k, cost k) ≤ 2 * R + 32 * α / 7 := by
  have hsource : 7 / 16 * (∑ k, source k) ≤ ∑ k, mass k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    linarith [hlower k]
  have hsrc : ∑ k, source k ≤ 16 / 7 := by linarith
  have hcostsum : ∑ k, cost k ≤ α * ∑ k, source k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hcost k)
  have hh := hcostsum.trans (mul_le_mul_of_nonneg_left hsrc hα)
  linarith

set_option linter.flexible false in
/-- For any threshold in the middle third, its rounded cut differs
from the input indicator on mass at most nine times the squared
weighted distance to the smoothed function. -/
theorem threshold_error (μ : X → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (s : X → Bool) (z : X → ℝ) (t : ℝ) (hlo : 1 / 3 ≤ t) (hhi : t ≤ 2 / 3) :
    (∑ x, if s x ≠ decide (t ≤ z x) then μ x else 0)
      ≤ 9 * ∑ x, μ x * ((if s x then 1 else 0) - z x)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  cases hs : s x <;> by_cases ht : t ≤ z x
  · simp [ht]
    calc
      μ x = 9 * (μ x * ((1/3 : ℝ)^2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (hn x)
        nlinarith [sq_nonneg (z x - 1/3)]
  · simp [ht]; exact mul_nonneg (hn x) (sq_nonneg _)
  · simp [ht]; exact mul_nonneg (hn x) (sq_nonneg _)
  · simp [ht]
    calc
      μ x = 9 * (μ x * ((1/3 : ℝ)^2)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (hn x)
        nlinarith [sq_nonneg (z x - 2/3)]

end Papers.LowTotalDegree.BCSHalting.WeightedCutBoundary
