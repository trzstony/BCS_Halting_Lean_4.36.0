module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFourier
import Mathlib.Tactic

/-! The independent coordinate choices in the three-player XOR decoder.
Odd fibers provide the exact reciprocal-level success factor. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORCoordinates

open ThreePlayerXORFourier Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Uniform coordinate selection from a nonempty Fourier index; the coordinate
for a zero index is a fixed legal fallback answer. -/
noncomputable def coordWeight (a₀ : A) (s : A → Bool) (a : A) : ℝ :=
  if level s = 0 then (if a = a₀ then 1 else 0) else
    if s a = true then (level s : ℝ)⁻¹ else 0

theorem coordWeight_nonneg (a₀ : A) (s : A → Bool) (a : A) :
    0 ≤ coordWeight a₀ s a := by
  unfold coordWeight
  split_ifs <;> positivity

theorem coordWeight_sum (a₀ : A) (s : A → Bool) : ∑ a, coordWeight a₀ s a = 1 := by
  by_cases h : level s = 0
  · simp [coordWeight, h]
  · simp only [coordWeight, h, ite_false]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (level s : ℝ) * (level s : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ (by exact_mod_cast h)

private def fiber (π : A → B) (s : A → Bool) (b : B) : Finset A :=
  univ.filter fun a => s a = true ∧ π a = b

omit [Fintype B] [DecidableEq A] in
private theorem filter_fiber_eq (π : A → B) (s : A → Bool) (b : B) :
    ((univ.filter fun a => s a = true).filter fun a => π a = b) = fiber π s b := by
  ext a
  simp [fiber]

omit [DecidableEq A] in
/-- An odd number of chosen inputs leaves at least one odd projection fiber. -/
theorem oddImage_pos_level (π : A → B) (s : A → Bool) (h : Odd (level s)) :
    0 < level (oddImage π s) := by
  have hs : level s = ∑ b, (fiber π s b).card := by
    unfold level
    simp only [← filter_fiber_eq]
    exact card_eq_sum_card_fiberwise (f := π) (fun _ _ => mem_univ _)
  by_contra! h0
  have hEmpty : (univ.filter fun b => oddImage π s b = true) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  have hEven (b : B) : Even (fiber π s b).card := by
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hb : b ∈ univ.filter fun b => oddImage π s b = true := by
      simpa only [mem_filter, mem_univ, true_and, oddImage, decide_eq_true_eq, fiber] using hodd
    rw [hEmpty] at hb
    simp at hb
  exact (Nat.not_even_iff_odd.mpr h) (by rw [hs]; exact Finset.even_sum _ fun b _ => hEven b)

omit [DecidableEq A] in
/-- Each odd fiber of the projection contains at least one chosen coordinate. -/
theorem level_oddImage_le_hits (π : A → B) (s : A → Bool) :
    level (oddImage π s) ≤ (univ.filter fun a =>
      s a = true ∧ oddImage π s (π a) = true).card := by
  let Q := univ.filter fun b => oddImage π s b = true
  have hcnt := sum_card_fiberwise_eq_card_filter (univ.filter fun a => s a = true) Q π
  have hdest : ((univ.filter fun a => s a = true).filter fun a => π a ∈ Q) =
      univ.filter fun a => s a = true ∧ oddImage π s (π a) = true := by
    ext a
    simp [Q]
  rw [hdest] at hcnt
  simp only [filter_fiber_eq] at hcnt
  calc
    level (oddImage π s) = ∑ _b ∈ Q, 1 := by simp [level, Q]
    _ ≤ ∑ b ∈ Q, (fiber π s b).card := by
      refine sum_le_sum fun b hb => ?_
      have hb' : Odd ((fiber π s b).card) := by
        simpa only [Q, mem_filter, mem_univ, true_and, oddImage, decide_eq_true_eq, fiber] using hb
      exact hb'.pos
    _ = _ := hcnt

/-- Acceptance probability conditional on the two measured Fourier indices. -/
noncomputable def projectionChance (π : A → B) (a₀ : A) (b₀ : B) (s : A → Bool)
    (t : B → Bool) : ℝ :=
  ∑ a, coordWeight a₀ s a * coordWeight b₀ t (π a)

theorem projectionChance_nonneg (π : A → B) (a₀ : A) (b₀ : B) (s : A → Bool)
    (t : B → Bool) : 0 ≤ projectionChance π a₀ b₀ s t :=
  sum_nonneg fun a _ => mul_nonneg (coordWeight_nonneg a₀ s a) (coordWeight_nonneg b₀ t (π a))

/-- The exact manuscript decoding factor, independent of the sizes of the
alphabet and of the fibers. -/
theorem one_div_level_le_projectionChance (π : A → B) (a₀ : A) (b₀ : B)
    (s : A → Bool) (h : Odd (level s)) :
    1 / (level s : ℝ) ≤ projectionChance π a₀ b₀ s (oddImage π s) := by
  let t := oddImage π s
  have ht : 0 < level t := oddImage_pos_level π s h
  have hs : 0 < level s := h.pos
  let Hits := univ.filter fun a => s a = true ∧ t (π a) = true
  have hH : (level t : ℝ) ≤ Hits.card := by
    exact_mod_cast level_oddImage_le_hits π s
  have hCs (a : A) :
      coordWeight a₀ s a * coordWeight b₀ t (π a) =
        if s a = true ∧ t (π a) = true then
          (level s : ℝ)⁻¹ * (level t : ℝ)⁻¹ else 0 := by
    by_cases ha : s a = true <;> by_cases hb : t (π a) = true <;>
      simp [coordWeight, hs.ne', ht.ne', ha, hb]
  have htR : 0 < (level t : ℝ) := by exact_mod_cast ht
  have hsR : 0 ≤ (level s : ℝ) := by positivity
  change 1 / (level s : ℝ) ≤ ∑ a, coordWeight a₀ s a * coordWeight b₀ t (π a)
  simp only [hCs]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    1 / (level s : ℝ) = (level t : ℝ) * ((level s : ℝ)⁻¹ * (level t : ℝ)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ htR.ne', mul_one, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (mul_nonneg (inv_nonneg.mpr hsR)
      (inv_nonneg.mpr htR.le))

#print axioms oddImage_pos_level
#print axioms one_div_level_le_projectionChance

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORCoordinates
