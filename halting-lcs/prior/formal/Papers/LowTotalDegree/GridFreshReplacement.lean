module

public import Papers.LowTotalDegree.GridSlotSupport
public import Papers.LowTotalDegree.BCSHalting.FreshNorm
public import Papers.LowTotalDegree.BCSHalting.FreshCostIdentities
import Mathlib.Tactic

/-! The two-leg check for the independent pair sampler, using different
question-indexed projections on its two slots. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H I B : Type} [Fintype Q] [Fintype A] [Fintype N]
  [Fintype H] [Fintype I] [Fintype B]

open scoped Classical in
/-- Weighted norm of columns whose first-slot symbol is wrong. -/
noncomputable def gridFreshLoss (p : Q → ℝ) (table : I → Q → A)
    (U : Q × Q → I → A → Matrix H B ℂ) : ℝ :=
  ∑ t : Q × Q, (p t.1 * p t.2) * ∑ i, ∑ a,
    if a ≠ table i t.1 then rectSquare (U t i a) else 0

open scoped Classical in
/-- The exact two-leg error bound, with the verifier's original pair
dilation and two separate symbol projections. The inputs are the two
one-slot costs before the checks are chained. -/
theorem grid_fresh_two_leg (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (table : I → Q → A)
    (U : I → Matrix N B ℂ) (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (V : Q × Q → Matrix H N ℂ) (E F : Q × Q → A → Matrix H H ℂ)
    (hEc : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    {l r : ℝ} :
    let K x a := CFC.sqrt (M x a)
    (√(∑ t : Q × Q, (p t.1 * p t.2) * ∑ a,
      rectSquare ((V t * K t.1 a - E t a * V t) * X)) ≤ l) →
    (√(∑ t : Q × Q, (p t.1 * p t.2) * ∑ a,
      rectSquare (V t * X * K t.2 a - F t a * V t * X)) ≤ r) →
    √(gridFreshLoss p table (fun t i a => V t * K t.1 a * (X * K t.2 (table i t.2) * U i))) ≤
      √(gridFreshLoss p table (fun t i a => E t a * (F t (table i t.2) * V t * X * U i)))
        + l + r := by
  dsimp only
  intro hl hr
  let K x a := CFC.sqrt (M x a)
  let w (t : Q × Q) := p t.1 * p t.2
  let keep (t : Q × Q) (i : I) (a : A) := a ≠ table i t.1
  let W (t : Q × Q) (i : I) := X * K t.2 (table i t.2) * U i
  let P (t : Q × Q) (a : A) := V t * K t.1 a
  let R (t : Q × Q) (a : A) := E t a * V t
  let L (t : Q × Q) (a : A) := V t * X * K t.2 a
  let B (t : Q × Q) (a : A) := F t a * V t * X
  have hK (x a) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he (x a) : K x a * K x a = M x a := CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hw (t : Q × Q) : 0 ≤ w t := mul_nonneg (hp _) (hp _)
  have hW (t : Q × Q) : (X * X - ∑ i, W t i * (W t i)ᴴ).PosSemidef := by
    have hc : ∑ a, K t.2 a * K t.2 a = 1 := by simp only [he, (hM t.2).2]
    simpa only [W, hX.eq] using
      fresh_gram_feasible U hU (K t.2) (hK t.2) hc (fun i => table i t.2) X
  have h₁ := (fresh_one_leg_state_replacement w hw W hX hW P R keep).trans
    (add_le_add le_rfl hl)
  have h₂ := (fresh_grouped_projection_replacement w hw U hU E hEc L B
    (fun t i => table i t.2) keep).trans (add_le_add le_rfl hr)
  simp only [P, R, W, keep, L, B, w, Matrix.mul_assoc] at h₁ h₂
  simp only [gridFreshLoss, Matrix.mul_assoc]
  linarith only [h₁, h₂]

/-- Keep the manuscript's round constant when combining both actual
replacement budgets. -/
theorem grid_fresh_pair_constant {θ e ε : ℝ} (hε : 0 ≤ ε)
    (hθ : θ ≤ 2 * √ε) (he : e ≤ 2 * ε) :
    (θ + √e) + (θ + √e + √(2 * e)) ≤ 10 * √ε := by
  have he₁ : √e ≤ 2 * √ε := by
    exact (Real.sqrt_le_sqrt (show e ≤ 4 * ε by linarith only [he, hε])).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
  have he₂ : √(2 * e) ≤ 2 * √ε := by
    exact (Real.sqrt_le_sqrt (show 2 * e ≤ 4 * ε by linarith only [he])).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
  linarith only [hθ, he₁, he₂]

/-- Combine asymmetric slot costs controlled only through the hidden
uniform-slot RMS. -/
theorem grid_fresh_pair_constant_sum {θ θ₁ θ₂ e ε : ℝ} (hε : 0 ≤ ε)
    (hθ : θ ≤ 2 * √ε) (hsum : θ₁ + θ₂ ≤ 2 * θ) (he : e ≤ 2 * ε) :
    (θ₁ + √e) + (θ₂ + √e + √(2 * e)) ≤ 10 * √ε := by
  have h := grid_fresh_pair_constant hε hθ he
  linarith only [h, hsum]

open scoped Classical in
/-- The ideal two-leg retained mass is precisely the weight of fine outcomes
with an error in the first slot and no error in the second slot. -/
theorem grid_fresh_retained_error_mass {G : Type} [Fintype G]
    (p : Q → ℝ) (table : I → Q → A) (W : I → Matrix N B ℂ)
    (P : Q × Q → G → Matrix N N ℂ) (hP : ∀ t, Comparison.IsPOVM (P t))
    (f g : Q × Q → G → A) :
    gridFreshLoss p table (fun t i a =>
      groupedE (f t) a * (groupedE (g t) (table i t.2) * Dilation.naimarkV (P t) * W i)) =
      ∑ t : Q × Q, (p t.1 * p t.2) * ∑ i,
        ∑ k ∈ univ.filter (fun k => g t k = table i t.2 ∧ f t k ≠ table i t.1),
          ((W i)ᴴ * P t k * W i).trace.re := by
  unfold gridFreshLoss
  refine sum_congr rfl fun t _ => congrArg ((p t.1 * p t.2) * ·) ?_
  exact sum_congr rfl fun i _ =>
    grouped_accept_error_mass (P t) (hP t) (W i) (g t) (f t) (table i t.2) (table i t.1)

end Papers.LowTotalDegree.Grid
