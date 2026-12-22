module

public import Papers.LowTotalDegree.GridSingleSlotMass
public import Papers.LowTotalDegree.GridRankOneDefect
import Mathlib.Tactic

/-! The actual finite law on fine output coordinates of the ordered
dilation. Marginal symbols are quantified without identifying its slots. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {N H A : Type} [Fintype N] [Fintype H]

/-- The fine probabilities of a normalized column sum to one after
the original rectangular isometry. -/
theorem grid_fine_distribution [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) (u : N → ℂ) (hu : vectorSquare u = 1) :
    (∀ j, 0 ≤ Complex.normSq ((V *ᵥ u) j)) ∧ ∑ j, Complex.normSq ((V *ᵥ u) j) = 1 := by
  classical
  refine ⟨fun _ => Complex.normSq_nonneg _, ?_⟩
  change vectorSquare (V *ᵥ u) = 1
  rw [← realForm_one_eq_vectorSquare, support_realForm, Matrix.mul_one, hV,
    realForm_one_eq_vectorSquare, hu]

open scoped Classical in
/-- A slot event under the fine law is the probability of its compressed
symbol effect, exactly. -/
theorem grid_fine_symbol_probability
    (V : Matrix H N ℂ) (u : N → ℂ) (label : H → A) (a : A) :
    (∑ j, if label j = a then Complex.normSq ((V *ᵥ u) j) else 0) =
      realForm (Vᴴ * symbolProjector label a * V) u u := by
  rw [← support_realForm]
  change _ = (star (V *ᵥ u) ⬝ᵥ (symbolProjector label a) *ᵥ (V *ᵥ u)).re
  simp only [symbolProjector, Matrix.mulVec_diagonal, dotProduct, Complex.re_sum, Pi.star_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : label j = a
  · simp only [h, ite_true, one_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
  · simp only [h, ite_false, zero_mul, mul_zero, Complex.zero_re]

open scoped Classical in
/-- Excluding one label gives the complement of that compressed
probability on a unit direction. -/
theorem grid_fine_symbol_error [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) (u : N → ℂ) (hu : vectorSquare u = 1)
    (label : H → A) (a : A) :
    (∑ j, if label j ≠ a then Complex.normSq ((V *ᵥ u) j) else 0) =
      1 - realForm (Vᴴ * symbolProjector label a * V) u u := by
  have h := sum_filter_add_sum_filter_not univ (fun j => label j = a)
    (fun j => Complex.normSq ((V *ᵥ u) j))
  simp only [sum_filter] at h
  rw [grid_fine_symbol_probability V u label a, (grid_fine_distribution V hV u hu).2] at h
  linarith only [h]

open scoped Classical in
/-- Under the fine law, the squared exclusive-mask difference is the
product probability of exactly one coordinate disagreement. -/
theorem grid_fine_exclusive_probability {w : ℝ} (hw : 0 ≤ w)
    (V : Matrix H N ℂ) (u : N → ℂ) (f g : H → A) :
    rectSquare
        (disagreeMask f (V * liftedRankOne w u * Vᴴ) -
          disagreeMask g (V * liftedRankOne w u * Vᴴ)) =
      w * ∑ j, ∑ i, if (f i = f j) ≠ (g i = g j) then
        Complex.normSq ((V *ᵥ u) i) * Complex.normSq ((V *ᵥ u) j) else 0 := by
  rw [grid_rank_one_isometric_lift]
  exact rank_one_exclusive_mass hw _ _ _

open scoped Classical in
/-- Subtracting the both-wrong event leaves the event of an error in
exactly the specified slot, with the other slot correct. -/
theorem grid_fine_error_difference (p : H → ℝ) (x z : H → A) (a b : A) :
    (∑ j, if z j ≠ b then p j else 0) -
      (∑ j, if x j ≠ a ∧ z j ≠ b then p j else 0) =
      ∑ j, if x j = a ∧ z j ≠ b then p j else 0 := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hx : x j = a <;> by_cases hz : z j = b <;> simp [hx, hz]

open scoped Classical in
/-- The two projected slot labels are computed simultaneously, including
when the original question points coincide. -/
theorem grid_fine_masked_column_probability
    (V : Matrix H N ℂ) (u : N → ℂ) (x z : H → A) (a b : A) :
    (∑ j, if x j = a ∧ z j ≠ b then Complex.normSq ((V *ᵥ u) j) else 0) =
      realForm (Vᴴ * symbolProjector (fun j => (x j = a ∧ z j ≠ b)) True * V) u u := by
  have h := grid_fine_symbol_probability V u (fun j => (x j = a ∧ z j ≠ b)) True
  simpa only [eq_iff_iff, iff_true] using h

end Papers.LowTotalDegree.Grid
