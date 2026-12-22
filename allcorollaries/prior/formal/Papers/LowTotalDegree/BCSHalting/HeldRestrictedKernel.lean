module
public import Papers.LowTotalDegree.BCSHalting.WeightedAlmostErgodic
public import Papers.LowTotalDegree.BCSHalting.HeldWalkError
public import Papers.LowTotalDegree.BCSHalting.WeightedRestrictedBoundary
import Mathlib.Tactic

/-! For a finite expanding block, normalize by its exact mass and
replace exits by holding. The resulting symmetric Markov law has
the expansion inequality with additive slack equal to the relative
boundary; this is the finite input to bounded ergodicity. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HeldRestrictedKernel
open Finset WeightedAlmostErgodic HeldWalkError WeightedCutBoundary
open WeightedRestrictedBoundary
open scoped BigOperators
variable {X : Type} [Fintype X] [DecidableEq X]

def restrMass (μ : X → ℝ) (B : X → Bool) (x : X) : ℝ :=
  if B x = true then μ x / cutMass μ B else 0

def heldWeight (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool) (x y : X) : ℝ :=
  (restricted w B x y + if B x = true ∧ x = y then exitWeight w B x else 0) / cutMass μ B

def inside (B s : X → Bool) (x : X) : Bool := B x && s x

omit [DecidableEq X] in
theorem restrMass_sum (μ : X → ℝ) (B : X → Bool) (hB : 0 < cutMass μ B) :
    ∑ x, restrMass μ B x = 1 := by
  have h (x : X) : restrMass μ B x = (if B x = true then μ x else 0) / cutMass μ B := by
    by_cases hx : B x = true <;> simp [restrMass, hx]
  simp_rw [h, ← sum_div]
  exact div_self hB.ne'

omit [DecidableEq X] in
theorem restrMass_nonneg (μ : X → ℝ) (B : X → Bool) (hμ : ∀ x, 0 ≤ μ x)
    (hB : 0 < cutMass μ B) (x : X) : 0 ≤ restrMass μ B x := by
  unfold restrMass
  split
  · exact div_nonneg (hμ x) hB.le
  · rfl

theorem heldWeight_nonneg (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool)
    (hw : ∀ x y, 0 ≤ w x y) (hB : 0 < cutMass μ B) (x y : X) :
    0 ≤ heldWeight μ w B x y := by
  unfold heldWeight restricted
  apply div_nonneg (add_nonneg ?_ ?_) hB.le
  · split
    · exact hw _ _
    · rfl
  · split
    · exact exit_nonneg w B hw _
    · rfl

theorem heldWeight_symm (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool)
    (hs : ∀ x y, w x y = w y x) (x y : X) :
    heldWeight μ w B x y = heldWeight μ w B y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp only [heldWeight, restricted, h, Ne.symm h, and_false, ite_false, add_zero]
    by_cases hx : B x = true <;> by_cases hy : B y = true <;> simp_all

theorem heldWeight_rows (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool)
    (hrow : ∀ x, ∑ y, w x y = μ x) (x : X) :
    ∑ y, heldWeight μ w B x y = restrMass μ B x := by
  simp only [heldWeight, ← sum_div, sum_add_distrib, restrMass, restricted]
  by_cases hx : B x = true
  · simp only [hx, true_and, sum_ite_eq, mem_univ, ite_true]
    congr 1
    rw [exitWeight, ← sum_add_distrib, ← hrow x]
    apply sum_congr rfl
    intro y _
    cases B y <;> simp
  · simp [hx]

omit [DecidableEq X] in
theorem local_cutMass (μ : X → ℝ) (B s : X → Bool) :
    cutMass (restrMass μ B) s = cutMass μ (inside B s) / cutMass μ B := by
  unfold cutMass
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  cases hb : B x <;> cases hs : s x <;> simp [restrMass, inside, hb, hs, cutMass]

theorem local_boundary (μ : X → ℝ) (w : X → X → ℝ) (B s : X → Bool) :
    boundary (heldWeight μ w B) s =
      boundary (fun x y => restricted w B x y / cutMass μ B) (inside B s) := by
  unfold boundary
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hxy : x = y
  · subst y
    cases hs : s x <;> cases hb : B x <;> simp [inside, hs, hb]
  · simp only [heldWeight, restricted, hxy, and_false, ite_false, add_zero]
    cases hbx : B x <;> cases hby : B y <;> cases hsx : s x <;> cases hsy : s y <;>
      simp [inside, hbx, hby, hsx, hsy]

theorem half_cut_bound (μ : X → ℝ) (w : X → X → ℝ) (B s : X → Bool)
    (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ x y, 0 ≤ w x y) (hB : 0 < cutMass μ B)
    {c : ℝ}
    (hex : ∀ t, (∀ x, t x = true → B x = true) →
      0 < cutMass μ t → cutMass μ t ≤ cutMass μ B / 2 → c * cutMass μ t ≤ boundary w t)
    (hhalf : cutMass (restrMass μ B) s ≤ 1 / 2) :
    c * cutMass (restrMass μ B) s ≤ boundary (heldWeight μ w B) s +
      boundary w B / cutMass μ B := by
  rw [local_cutMass] at hhalf ⊢
  have hsmall : cutMass μ (inside B s) ≤ cutMass μ B / 2 := by
    have h := (div_le_iff₀ hB).mp hhalf
    linarith
  by_cases hS : 0 < cutMass μ (inside B s)
  · have hx (x : X) : inside B s x = true → B x = true := by
      intro h
      exact (Bool.and_eq_true_iff.mp h).1
    have hh := normalized_ge w hw (inside B s) B hx _ c _ hB
      (hex (inside B s) hx hS hsmall)
    rw [← local_boundary, sub_div, mul_div_assoc] at hh
    exact sub_le_iff_le_add.mp hh
  · have hz := le_antisymm (le_of_not_gt hS) (cutMass_nonneg μ (inside B s) hμ)
    rw [hz, zero_div, mul_zero]
    apply add_nonneg
    · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
        split
        · exact heldWeight_nonneg μ w B hw hB _ _
        · rfl
    · exact div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => by
        split
        · exact hw _ _
        · rfl) hB.le

theorem held_expansion (μ : X → ℝ) (w : X → X → ℝ) (B s : X → Bool)
    (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hB : 0 < cutMass μ B) {c : ℝ}
    (hex : ∀ t, (∀ x, t x = true → B x = true) →
      0 < cutMass μ t → cutMass μ t ≤ cutMass μ B / 2 → c * cutMass μ t ≤ boundary w t) :
    c * min (cutMass (restrMass μ B) s) (cutMass (restrMass μ B) (fun i => !s i)) ≤
      boundary (heldWeight μ w B) s + boundary w B / cutMass μ B := by
  have hsum := cutMass_split (restrMass μ B) s
  rw [restrMass_sum μ B hB] at hsum
  rcases le_total (cutMass (restrMass μ B) s) (cutMass (restrMass μ B) (fun i => !s i)) with hh | hh
  · rw [min_eq_left hh]
    exact half_cut_bound μ w B s hμ hw hB hex (by linarith only [hh, hsum])
  · rw [min_eq_right hh]
    have hEq : boundary (heldWeight μ w B) (fun i => !s i) = boundary (heldWeight μ w B) s := by
      have e1 := symmetricCut_eq (heldWeight μ w B) (heldWeight_symm μ w B hs) s
      have e2 := symmetricCut_eq (heldWeight μ w B) (heldWeight_symm μ w B hs) (fun i => !s i)
      have he : symmetricCut (heldWeight μ w B) (fun i => !s i) =
          symmetricCut (heldWeight μ w B) s := by
        unfold symmetricCut
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        cases hi : s i <;> cases hj : s j <;> simp [hi, hj]
      linarith only [e1, e2, he]
    rw [← hEq]
    exact half_cut_bound μ w B (fun i => !s i) hμ hw hB hex (by linarith only [hh, hsum])

end Papers.LowTotalDegree.BCSHalting.HeldRestrictedKernel
