module
public import Papers.LowTotalDegree.BCSHalting.WeightedCutBoundary
import Mathlib.Tactic

/-! Cut bookkeeping for approximating an invariant projection by
a union of the greedy blocks (the finite part of §6 Step 5). -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutMinority
open scoped BigOperators
open Finset WeightedCutBoundary
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]

def minority (label : X → J) (s : X → Bool) (orient : J → Bool) (j : J) (x : X) : Bool :=
  decide (label x = j) && (s x == orient j)

omit [Fintype X] in
theorem per_edge (label : X → J) (s : X → Bool) (orient : J → Bool)
    (x y : X) (w : ℝ) (hw : 0 ≤ w) :
    (∑ j, if minority label s orient j x ≠ minority label s orient j y then w else 0) ≤
      (if s x ≠ s y then w else 0) + 2 * (if label x ≠ label y then w else 0) := by
  classical
  by_cases hxy : label x = label y
  · rw [Finset.sum_eq_single (label x)]
    · have hn : ¬label x ≠ label y := not_not_intro hxy
      simp only [ite_eq_right hn, mul_zero, add_zero]
      unfold minority
      rw [← hxy]
      simp only [decide_true, Bool.true_and]
      cases s x <;> cases s y <;> cases orient (label x) <;> simp
    · intro j _ hj
      unfold minority
      simp [Ne.symm hj, ← hxy]
    · simp
  · rw [ite_eq_left hxy]
    have hle (j : J) :
        (if minority label s orient j x ≠ minority label s orient j y then w else 0) ≤
          (if label x = j then w else 0) + (if label y = j then w else 0) := by
      by_cases hx : label x = j <;> by_cases hy : label y = j
      · exact False.elim (hxy (hx.trans hy.symm))
      · simp only [hx, hy, ite_true, ite_false, add_zero]
        split <;> simp [hw]
      · simp only [hx, hy, ite_true, ite_false, zero_add]
        split <;> simp [hw]
      · simp [minority, hx, hy]
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
    rw [Finset.sum_add_distrib] at hh
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
    have hn : 0 ≤ if s x ≠ s y then w else 0 := by split <;> simp [hw]
    linarith

theorem sum_minority_boundaries (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (label : X → J) (s : X → Bool) (orient : J → Bool) :
    (∑ j, boundary w (minority label s orient j)) ≤
      boundary w s + ∑ j, boundary w (fun x => decide (label x = j)) := by
  have htotal :
      (∑ j, symmetricCut w (minority label s orient j)) ≤
        symmetricCut w s + 2 * ∑ x, ∑ y, if label x ≠ label y then w x y else 0 := by
    unfold symmetricCut
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ => per_edge label s orient x y (w x y) (hn x y)
  simp_rw [symmetricCut_eq w hs, ← Finset.mul_sum, ← sum_boundaries_eq w label] at htotal
  linarith


noncomputable def cutMass (μ : X → ℝ) (s : X → Bool) : ℝ :=
  ∑ x, if s x = true then μ x else 0

theorem minority_mass_eq_error (μ : X → ℝ) (label : X → J) (s : X → Bool)
    (orient : J → Bool) :
    (∑ j, cutMass μ (minority label s orient j)) =
      ∑ x, if s x ≠ !(orient (label x)) then μ x else 0 := by
  classical
  unfold cutMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (label x)]
  · simp only [minority, decide_true, Bool.true_and]
    cases s x <;> cases orient (label x) <;> simp
  · intro j _ hj
    simp [minority, Ne.symm hj]
  · simp

theorem union_approximation (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (μ : X → ℝ)
    (label : X → J) (s : X → Bool) (orient : J → Bool) (exceptional : J)
    (c M : ℝ) (hc : 0 < c)
    (hex : cutMass μ (minority label s orient exceptional) ≤ M)
    (hExpand : ∀ j ≠ exceptional,
      c * cutMass μ (minority label s orient j) ≤ boundary w (minority label s orient j)) :
    (∑ x, if s x ≠ !(orient (label x)) then μ x else 0) ≤
      M + (boundary w s + ∑ j, boundary w (fun x => decide (label x = j))) / c := by
  classical
  have hp (j : J) : 0 ≤ boundary w (minority label s orient j) := by
    unfold boundary
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split <;> simp [hn]
  have hpoint (j : J) :
      c * cutMass μ (minority label s orient j) ≤ boundary w (minority label s orient j) +
        if j = exceptional then c * M else 0 := by
    by_cases hj : j = exceptional
    · subst j
      simp only [ite_true]
      exact (mul_le_mul_of_nonneg_left hex hc.le).trans (le_add_of_nonneg_left (hp _))
    · simpa only [hj, ite_false, add_zero] using hExpand j hj
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
  rw [← Finset.mul_sum, minority_mass_eq_error, Finset.sum_add_distrib] at hh
  simp only [Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hh
  have hmin := sum_minority_boundaries w hn hs label s orient
  have hbound : c * (∑ x, if s x ≠ !(orient (label x)) then μ x else 0) ≤
      c * (M + (boundary w s + ∑ j, boundary w (fun x => decide (label x = j))) / c) := by
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith
  exact le_of_mul_le_mul_left hbound hc

end Papers.LowTotalDegree.BCSHalting.WeightedCutMinority
