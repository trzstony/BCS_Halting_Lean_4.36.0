module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutReplacement
import Mathlib.Tactic

/-! Exact finite Dirichlet-boundary comparison after replacing block
exits by holding and normalizing the block mass. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedRestrictedBoundary
open scoped BigOperators
open WeightedCutBoundary WeightedCutGlobal
variable {X : Type} [Fintype X]

noncomputable def restricted (w : X → X → ℝ) (block : X → Bool) (x y : X) : ℝ :=
  if block x = true ∧ block y = true then w x y else 0

theorem restricted_boundary_ge (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (s block : X → Bool) (hsub : ∀ x, s x = true → block x = true) :
    boundary w s - boundary w block ≤ boundary (restricted w block) s := by
  apply sub_le_iff_le_add.mpr
  unfold boundary
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  unfold restricted
  by_cases h : s x = true ∧ s y = false
  · have hx := hsub x h.1
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hy : block y = true
    · simp [hx, hy]
    · simp [hx, Bool.eq_false_iff.mpr hy]
  · rw [ite_eq_right h, ite_eq_right h, zero_add]
    split
    · exact hn x y
    · exact le_rfl

theorem normalized_ge (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (s block : X → Bool) (hsub : ∀ x, s x = true → block x = true)
    (B c M : ℝ) (hB : 0 < B) (hexpand : c * M ≤ boundary w s) :
    (c * M - boundary w block) / B ≤
      boundary (fun x y => restricted w block x y / B) s := by
  have h := (sub_le_sub_right hexpand (boundary w block)).trans
    (restricted_boundary_ge w hn s block hsub)
  have he : boundary (fun x y => restricted w block x y / B) s =
      boundary (restricted w block) s / B := by
    unfold boundary
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp
  rw [he]
  exact div_le_div_of_nonneg_right h hB.le

end Papers.LowTotalDegree.BCSHalting.WeightedRestrictedBoundary
