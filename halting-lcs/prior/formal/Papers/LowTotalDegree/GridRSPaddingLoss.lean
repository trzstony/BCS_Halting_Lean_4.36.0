module

public import Papers.LowTotalDegree.GridRSPadding
import Mathlib.Tactic

/-! The mean axis loss is multiplied by the retained-coordinate
fraction under padding that ignores the new coordinates. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {I J A S : Type} [Fintype I] [Fintype J] [Fintype A] [Nonempty A]
  [DecidableEq I] [DecidableEq J]

noncomputable def axisLossAt {D : Type} [DecidableEq D] [Fintype D]
    (C : Finset (A → S)) (hC : C.Nonempty) (f : (D → A) → S) (i : D) : ℝ :=
  𝔼 x, localCodeDistance C hC (fun a => f (update x i a))

omit [Nonempty A] in
theorem constant_loss_zero (C : Finset (A → S)) (hC : C.Nonempty)
    (s : S) (hs : (fun _ : A => s) ∈ C) :
    localCodeDistance C hC (fun _ : A => s) = 0 := by
  refine le_antisymm ((localCodeDistance_le C hC _ ⟨_, hs⟩).trans ?_) ?_
  · simp [distance, mismatch]
  · unfold localCodeDistance
    exact Finset.le_inf' _ _ (fun b _ => expect_nonneg fun x _ => mismatch_nonneg _ _)

theorem padded_axis_left (C : Finset (A → S)) (hC : C.Nonempty)
    (f : (I → A) → S) (i : I) :
    axisLossAt C hC (padded (J := J) f) (Sum.inl i) = axisLossAt C hC f i := by
  unfold axisLossAt
  simp_rw [padded_update_left]
  let e := Equiv.sumArrowEquivProdArrow I J A
  calc
    _ = 𝔼 p : (I → A) × (J → A), localCodeDistance C hC (fun a => f (update p.1 i a)) :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp

omit [Nonempty A] in
theorem padded_axis_right (C : Finset (A → S)) (hC : C.Nonempty)
    (hConst : ∀ s, (fun _ : A => s) ∈ C) (f : (I → A) → S) (j : J) :
    axisLossAt C hC (padded (J := J) f) (Sum.inr j) = 0 := by
  unfold axisLossAt
  simp_rw [padded_update_right, constant_loss_zero C hC _ (hConst _)]
  simp

theorem padded_axis_mean (C : Finset (A → S)) (hC : C.Nonempty)
    (hConst : ∀ s, (fun _ : A => s) ∈ C) (f : (I → A) → S) [Nonempty I] :
    (𝔼 i : I ⊕ J, axisLossAt C hC (padded f) i) =
      ((Fintype.card I : ℝ) / (Fintype.card I + Fintype.card J)) *
        𝔼 i : I, axisLossAt C hC f i := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type,
    padded_axis_left, padded_axis_right C hC hConst, sum_const_zero, add_zero]
  have hi : (0 : ℝ) < Fintype.card I := by positivity
  field_simp

end Papers.LowTotalDegree.Grid
