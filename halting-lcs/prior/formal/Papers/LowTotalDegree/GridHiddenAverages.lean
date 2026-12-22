module

public import Papers.LowTotalDegree.GridJointAveraging
import Mathlib.Tactic

/-! Evaluate weighted hidden-slot sums on the actual ordered-product law. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {Q I : Type} [Fintype Q] [Fintype I]

abbrev HiddenPair (Q : Type) := Bool × (Q × Q)

/-- The designated error slot and its other slot are slots of the same
ordered question, even when the point values coincide. -/
def hiddenTested (t : HiddenPair Q) : Q := if t.1 then t.2.2 else t.2.1

def hiddenOther (t : HiddenPair Q) : Q := if t.1 then t.2.1 else t.2.2

def flipHiddenSlot (t : HiddenPair Q) : HiddenPair Q := (!t.1, t.2)

noncomputable def hiddenColumnWeight (p : Q → ℝ) (w : I → ℝ) (t : HiddenPair Q × I) : ℝ :=
  (1 / 2) * (p t.1.2.1 * p t.1.2.2) * w t.2

/-- Flipping the hidden slot leaves the underlying ordered pair unchanged,
and so preserves any weighted statistic after flipping its argument. -/
theorem grid_hidden_flip_average (p : Q → ℝ) (w : I → ℝ) (u : HiddenPair Q → I → ℝ) :
    (∑ t, hiddenColumnWeight p w t * u (flipHiddenSlot t.1) t.2) =
      ∑ t, hiddenColumnWeight p w t * u t.1 t.2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, flipHiddenSlot, Bool.not_true, Bool.not_false,
    hiddenColumnWeight, add_comm]

/-- Point prediction is averaged uniformly over either of the true slots. -/
theorem grid_hidden_point_average (p : Q → ℝ) (hp : ∑ q, p q = 1)
    (w : I → ℝ) (e : I → Q → ℝ) :
    (∑ t, hiddenColumnWeight p w t * e t.2 (hiddenTested t.1)) =
      ∑ i, w i * ∑ q, p q * e i q := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hiddenColumnWeight, hiddenTested,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [← mul_sum, ← sum_mul, hp, one_mul, mul_assoc]
  have hh : (∑ q, p q * ∑ i, w i * e i q) = ∑ i, w i * ∑ q, p q * e i q := by
    calc
      _ = ∑ q, ∑ i, w i * (p q * e i q) := by simp only [mul_sum, mul_left_comm (p _)]
      _ = ∑ i, ∑ q, w i * (p q * e i q) := sum_comm
      _ = _ := by simp only [mul_sum]
  rw [hh]
  ring


/-- The product of the two base-mode errors uses independent points before
the true hidden slot is selected. -/
theorem grid_hidden_base_product (p : Q → ℝ) (w : I → ℝ) (e : I → Q → ℝ) :
    (∑ t, hiddenColumnWeight p w t * (e t.2 (hiddenOther t.1) * e t.2 (hiddenTested t.1))) =
      ∑ i, w i * ∑ x, ∑ z, (p x * p z) * (e i x * e i z) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hiddenColumnWeight,
    hiddenTested, hiddenOther,
    Bool.false_eq_true, ite_false, ite_true]
  have he (x z : Q) (i : I) : 1 / 2 * (p x * p z) * w i * (e i z * e i x) =
      1 / 2 * (w i * ((p x * p z) * (e i x * e i z))) := by ring
  have he' (x z : Q) (i : I) : 1 / 2 * (p x * p z) * w i * (e i x * e i z) =
      1 / 2 * (w i * ((p x * p z) * (e i x * e i z))) := by ring
  simp only [he, he', ← mul_sum, ← add_mul]
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul]
  calc
    _ = ∑ x, ∑ i, ∑ z, w i * (p x * p z * (e i x * e i z)) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ x, ∑ z, w i * (p x * p z * (e i x * e i z)) := sum_comm
    _ = _ := by simp only [mul_sum]


end Papers.LowTotalDegree.Grid
