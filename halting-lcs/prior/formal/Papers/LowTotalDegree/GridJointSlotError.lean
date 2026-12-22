module

public import Papers.LowTotalDegree.GridRankOne
import Mathlib.Tactic

/-! Conditional finite-law step of the two-slot rank-one argument.
The event containment retains both labels of every ordered question. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {G A : Type} [Fintype G]

omit [Fintype G] in
/-- If the first draw is correct at x and wrong at z, and the second draw
differs at z, it either errs at x or the draws differ at precisely one slot. -/
theorem grid_pair_error_event_subset (x z : G → A) (tx tz : A) (i j : G)
    (hx : x i = tx) (hz : z i ≠ tz) (hd : z i ≠ z j) :
    (z i ≠ tz ∧ x j ≠ tx) ∨ ((x i = x j) ≠ (z i = z j)) := by
  by_cases h : x j = tx
  · exact Or.inr (fun hh => hd (hh.mp (hx.trans h.symm)))
  · exact Or.inl ⟨hz, h⟩

open scoped Classical in
/-- The pointwise inequality used before averaging the prediction errors.
The two draws have the same finite law; the sampler may keep separate
answer maps even if the two sampled points coincide. -/
theorem grid_pair_remainder_pointwise
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (x z : G → A) (tx tz : A) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmode : ∀ a, a ≠ tz → (∑ j, if z j = a then p j else 0) ≤ 1 / 2 + lam) :
    let qx := ∑ i, if x i ≠ tx then p i else 0
    let qz := ∑ i, if z i ≠ tz then p i else 0
    let qboth := ∑ i, if x i ≠ tx ∧ z i ≠ tz then p i else 0
    let loss := ∑ i, ∑ j, if (x i = x j) ≠ (z i = z j) then p i * p j else 0
    qz - qboth ≤ qz / 2 + lam * qz + qz * qx + loss := by
  dsimp only
  let qx := ∑ i, if x i ≠ tx then p i else 0
  let qz := ∑ i, if z i ≠ tz then p i else 0
  let qboth := ∑ i, if x i ≠ tx ∧ z i ≠ tz then p i else 0
  let loss := ∑ i, ∑ j, if (x i = x j) ≠ (z i = z j) then p i * p j else 0
  let qone := ∑ i, if x i = tx ∧ z i ≠ tz then p i else 0
  let catchMass := ∑ i, ∑ j, if (x i = tx ∧ z i ≠ tz) ∧ z i ≠ z j then p i * p j else 0
  have hd (i : G) : 1 - (∑ j, if z j = z i then p j else 0) =
      ∑ j, if z i ≠ z j then p j else 0 := by
    rw [← hp1, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : z j = z i
    · simp [h]
    · have h' : z i ≠ z j := Ne.symm h
      simp [h, h']
  have hlo : (1 / 2 - lam) * qone ≤ catchMass := by
    unfold qone catchMass
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : x i = tx ∧ z i ≠ tz
    · rw [ite_eq_left h]
      have he (j : G) : ((x i = tx ∧ z i ≠ tz) ∧ z i ≠ z j) = (z i ≠ z j) :=
        propext (and_iff_right h)
      rw [show (∑ j, if (x i = tx ∧ z i ≠ tz) ∧ z i ≠ z j then p i * p j else 0) =
          ∑ j, if z i ≠ z j then p i * p j else 0 by simp only [he]]
      have hb : 1 / 2 - lam ≤ ∑ j, if z i ≠ z j then p j else 0 := by
        rw [← hd i]
        linarith only [hmode (z i) h.2]
      have hc := mul_le_mul_of_nonneg_left hb (hp i)
      simp only [mul_sum] at hc
      rw [mul_comm (p i) (1 / 2 - lam)] at hc
      simpa only [mul_ite, mul_zero] using hc
    · simp [h]
  have hprod : (∑ i, ∑ j, if z i ≠ tz ∧ x j ≠ tx then p i * p j else 0) = qz * qx := by
    unfold qz qx
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : z i ≠ tz <;> simp [h, mul_sum, mul_ite]
  have hup : catchMass ≤ qz * qx + loss := by
    unfold catchMass loss
    rw [← hprod, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hh := mul_nonneg (hp i) (hp j)
    by_cases h : (x i = tx ∧ z i ≠ tz) ∧ z i ≠ z j
    · rcases grid_pair_error_event_subset x z tx tz i j h.1.1 h.1.2 h.2 with hl | hr
      · rw [ite_eq_left h, ite_eq_left hl, le_add_iff_nonneg_right]
        exact ite_nonneg hh le_rfl
      · rw [ite_eq_left h, ite_eq_left hr, le_add_iff_nonneg_left]
        exact ite_nonneg hh le_rfl
    · rw [ite_eq_right h]
      exact add_nonneg (ite_nonneg hh le_rfl)
        (ite_nonneg hh le_rfl)
  have hsplit : qz = qone + qboth := by
    unfold qz qone qboth
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x i = tx <;> by_cases hz : z i = tz <;> simp [hx, hz]
  have hb : 0 ≤ qboth := sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl
  have hle : qone ≤ qz := by linarith only [hsplit, hb]
  have hplus := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / 2 + lam by positivity)
  change qz - qboth ≤ qz / 2 + lam * qz + qz * qx + loss
  linarith only [hlo.trans hup, hplus, hsplit]

end Papers.LowTotalDegree.Grid
