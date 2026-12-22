module

public import Papers.LowTotalDegree.GridFreshReplacement
public import Papers.LowTotalDegree.GridSlotSupport
import Mathlib.Tactic

/-! The discarded fresh columns and the hidden slot arithmetic. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators ComplexOrder MatrixOrder

variable {Q A N B I : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype B] [Fintype I]

omit [Fintype Q] [Fintype A] [Fintype N] [Fintype B] [Fintype I] in
/-- Average the two fresh bounds without imposing a symmetry on the
original ordered-pair strategy. -/
theorem grid_hidden_slot_fresh_norm {s a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : √s ≤ √a + c) (h₂ : √s ≤ √b + d) :
    √s ≤ √((a + b) / 2) + (c + d) / 2 := by
  linarith only [h₁, h₂, grid_hidden_slot_rms ha hb]

open scoped Classical in
/-- For the discarded columns, changing the order of X and the point
Kraus operator costs exactly the X-commutator RMS. No pair law enters. -/
theorem grid_fresh_discarded_norm
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (table : I → Q → A) (U : I → Matrix N B ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    let K x a := CFC.sqrt (M x a)
    let s := ∑ x, p x * ∑ i, ∑ a, if a ≠ table i x then rectSquare (K x a * X * U i) else 0
    let lost := ∑ x, p x * ∑ i, ∑ a, if a ≠ table i x then rectSquare (X * K x a * U i) else 0
    √lost ≤ √s + √(2 * blockDefect p M X) := by
  dsimp only
  let K x a := CFC.sqrt (M x a)
  have h := fresh_one_leg_replacement p hp U hU (fun x a => X * K x a)
    (fun x a => K x a * X) (fun x i a => a ≠ table i x)
  have hc := block_sqrt_commutator_budget p hp₁ hp M (fun x a => (hM x).1 a)
    (fun x => (hM x).2) hX
  have hr (x : Q) (a : A) : rectSquare (X * K x a - K x a * X) =
      hsSquare (K x a * X - X * K x a) := by
    rw [← neg_sub (K x a * X), rectSquare_neg]
    rfl
  simp only [hr] at h
  have h' := h.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hc))
  convert h' using 1
  · congr 1
    refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun i _ => ?_)
    exact sum_congr rfl fun a _ => by by_cases hh : a ≠ table i x <;> simp [hh, K]
  · congr 2
    refine sum_congr rfl fun x _ => congrArg (p x * ·) (sum_congr rfl fun i _ => ?_)
    exact sum_congr rfl fun a _ => by by_cases hh : a ≠ table i x <;> simp [hh, K]

end Papers.LowTotalDegree.Grid
