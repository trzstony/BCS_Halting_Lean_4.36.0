module

public import Papers.LowTotalDegree.GridFreshCost
public import Papers.LowTotalDegree.GridFreshLost
public import Papers.LowTotalDegree.GridSlotRootBudget
import Mathlib.Tactic

/-! The actual fresh filter on the grid, first in a single orientation
and then averaged using the hidden verifier slot. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H I B : Type} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype H] [Fintype I] [Fintype B]

set_option maxHeartbeats 450000 in
-- Normalize the nested expectations under the exact two-leg identities.
open scoped Classical in
theorem grid_fresh_pair_oriented_cost [Nonempty Q]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (table : I → Q → A) (U : I → Matrix N B ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E F : Q × Q → A → Matrix H H ℂ) (hEc : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (W' : Option (Q → A) → Matrix N N ℂ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    let e := blockDefect p M X
    let K q a := CFC.sqrt (M q a)
    let θL := meanHS (fun t a => localDilationError (V t) (E t a) (M t.1 a) * X)
    let θR := meanHS (fun t a => localDilationError (V t) (F t a) (M t.2 a) * X)
    (∀ f, W' (some f) = ∑ q, (p q : ℂ) • ∑ i ∈ univ.filter (fun i => table i = f),
      (X * K q (table i q) * U i) * (X * K q (table i q) * U i)ᴴ) →
    let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
    let L := gridFreshLoss p table (fun t i a => E t a * (F t (table i t.2) * V t * X * U i))
    √s' ≤ √L + (θL + √e) + (θR + √e + √(2 * e)) := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let K q a := CFC.sqrt (M q a)
  let e := blockDefect p M X
  let θL := meanHS (fun t a => localDilationError (V t) (E t a) (M t.1 a) * X)
  let θR := meanHS (fun t a => localDilationError (V t) (F t a) (M t.2 a) * X)
  let C q i := X * K q (table i q) * U i
  dsimp only
  intro hret
  have hp₁ : ∑ x, p x = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hp (x : Q) : 0 ≤ p x := by positivity
  have hfst (T : Q → ℝ) : (𝔼 t : Q × Q, T t.1) = 𝔼 q, T q := by
    simp only [Fintype.expect_prod_type, Fintype.expect_const]
  have hsnd (T : Q → ℝ) : (𝔼 t : Q × Q, T t.2) = 𝔼 q, T q := by
    simp only [Fintype.expect_prod_type, Fintype.expect_const]
  have hleft := (grid_slot_sqrt_costs Prod.fst hfst M hM V hV E hX
    (show meanHS (fun t a => localDilationError (V t) (E t a) (M t.1 a) * X) ≤ θL from le_rfl)).1
  have hright := (grid_slot_sqrt_costs Prod.snd hsnd M hM V hV F hX
    (show meanHS (fun t a => localDilationError (V t) (F t a) (M t.2 a) * X) ≤ θR from le_rfl)).2
  have hpq (t : Q × Q) : (Fintype.card (Q × Q) : ℝ)⁻¹ = p t.1 * p t.2 := by
    simp only [Fintype.card_prod, Nat.cast_mul, p, _root_.mul_inv_rev]
  have hnorm (D : Q × Q → A → Matrix H N ℂ) :
      meanHS D = √(∑ t, (p t.1 * p t.2) * ∑ a, rectSquare (D t a)) := by
    rw [meanHS, grid_uniform_expect_sum]
    exact congrArg Real.sqrt (sum_congr rfl fun t _ => by rw [hpq t])
  have h₁ := grid_fresh_two_leg p hp table U hU hX V E F hEc M hM
    (l := θL + √e) (r := θR + √e + √(2 * e))
    (by
      rw [← hnorm (fun t a => (V t * K t.1 a - E t a * V t) * X)]
      exact hleft)
    (by
      rw [← hnorm (fun t a => V t * X * K t.2 a - F t a * V t * X)]
      exact hright)
  have hcost := grid_fresh_independent_cost p hp₁ table V hV M hM C
  have hret' := grid_fresh_returned_cost p M table C W' hret
  rw [← hret'] at hcost
  have heq : gridFreshLoss p table (fun t i a => V t * K t.1 a * (X * K t.2 (table i t.2) * U i)) =
      ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re := by
    simpa only [Matrix.mul_assoc, C, K] using hcost
  rw [heq] at h₁
  exact h₁

end Papers.LowTotalDegree.Grid
