module

public import Papers.LowTotalDegree.GridJointSlotError
public import Papers.LowTotalDegree.GridConstants
import Mathlib.Tactic

/-! Weighted pointwise error estimates and the exact joint-error bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {T A : Type} [Fintype T] [Fintype A]

omit [Fintype T] in
/-- A non-modal symbol has mass at most one half; applying an additive
slot perturbation gives the needed non-modal bound for the new law. -/
theorem grid_nonmode_mass (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (m : A) (hm : ∀ a, p a ≤ p m)
    {l : ℝ} (hl : ∀ a, |q a - p a| ≤ l) (a : A) (ha : a ≠ m) : q a ≤ 1 / 2 + l := by
  classical
  have hpair : p a + p m ≤ 1 := by
    rw [← hp1]
    exact (sum_le_sum_of_subset_of_nonneg
      (show ({a, m} : Finset A) ⊆ univ from subset_univ _) (fun i _ _ => hp i)).trans_eq'
        (by rw [sum_pair ha])
  have haq := (le_abs_self (q a - p a)).trans (hl a)
  linarith only [hpair, hm a, haq]

omit [Fintype A] in
/-- Weighted scalar Cauchy--Schwarz with exactly the original weights. -/
theorem grid_weighted_product_abs (p a b : T → ℝ) (hp : ∀ t, 0 ≤ p t) :
    (∑ t, p t * |a t| * |b t|) ≤
      √(∑ t, p t * a t ^ 2) * √(∑ t, p t * b t ^ 2) := by
  let u t := √(p t) * |a t|
  let v t := √(p t) * |b t|
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset T) u v
  have h₁ (t : T) : u t * v t = p t * |a t| * |b t| := by
    calc
      _ = (√(p t)) ^ 2 * |a t| * |b t| := by simp only [u, v]; ring
      _ = _ := by rw [Real.sq_sqrt (hp t)]
  have h₂ (t : T) : (u t) ^ 2 = p t * a t ^ 2 := by
    simp only [u, mul_pow, Real.sq_sqrt (hp t), sq_abs]
  have h₃ (t : T) : (v t) ^ 2 = p t * b t ^ 2 := by
    simp only [v, mul_pow, Real.sq_sqrt (hp t), sq_abs]
  simp only [h₁, h₂, h₃] at hc
  have han : 0 ≤ ∑ t, p t * a t ^ 2 := sum_nonneg fun t _ => mul_nonneg (hp t) (sq_nonneg _)
  have hbn : 0 ≤ ∑ t, p t * b t ^ 2 := sum_nonneg fun t _ => mul_nonneg (hp t) (sq_nonneg _)
  have hn (t : T) : 0 ≤ p t * |a t| * |b t| := mul_nonneg (mul_nonneg (hp t) (abs_nonneg _))
    (abs_nonneg _)
  apply (sq_le_sq₀ (sum_nonneg fun t _ => hn t) (by positivity)).mp
  rwa [mul_pow, Real.sq_sqrt han, Real.sq_sqrt hbn]

omit [Fintype A] in
/-- A weighted slot deviation paired with an error contributes at most
its RMS times the square root of the error mass. -/
theorem grid_weighted_deviation_error (p a b : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1) {θ : ℝ}
    (hθ : √(∑ t, p t * a t ^ 2) ≤ θ) :
    (∑ t, p t * |a t| * b t) ≤ θ * √(∑ t, p t * b t) := by
  have hs : (∑ t, p t * b t ^ 2) ≤ ∑ t, p t * b t := by
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hb t).2 (hb t).1
  have ht := grid_weighted_product_abs p a b hp
  simp only [abs_of_nonneg (hb _).1] at ht
  exact ht.trans (mul_le_mul hθ (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hθ))

omit [Fintype A] in
/-- Replace the two error probabilities in their product separately.
The comparison is valid for a shared ensemble without renormalizing its weights. -/
theorem grid_weighted_two_error_replace
    (p x z x₀ z₀ : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1) (hz₀ : ∀ t, 0 ≤ z₀ t ∧ z₀ t ≤ 1)
    {θ : ℝ} (hΔx : √(∑ t, p t * (x t - x₀ t) ^ 2) ≤ θ)
    (hΔz : √(∑ t, p t * (z t - z₀ t) ^ 2) ≤ θ) :
    (∑ t, p t * (x t * z t)) ≤ (∑ t, p t * (x₀ t * z₀ t)) +
      θ * (√(∑ t, p t * x t) + √(∑ t, p t * z₀ t)) := by
  have h₁ := grid_weighted_deviation_error p (fun t => z t - z₀ t) x hp hx hΔz
  have h₂ := grid_weighted_deviation_error p (fun t => x t - x₀ t) z₀ hp hz₀ hΔx
  have hdiff : (∑ t, p t * (x t * z t)) ≤ (∑ t, p t * (x₀ t * z₀ t)) +
      (∑ t, p t * |z t - z₀ t| * x t) + (∑ t, p t * |x t - x₀ t| * z₀ t) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hx' := mul_le_mul_of_nonneg_right (le_abs_self (x t - x₀ t)) (hz₀ t).1
    have hz' := mul_le_mul_of_nonneg_right (le_abs_self (z t - z₀ t)) (hx t).1
    nlinarith only [mul_le_mul_of_nonneg_left hx' (hp t), mul_le_mul_of_nonneg_left hz' (hp t)]
  linarith only [hdiff, h₁, h₂, mul_add θ (√(∑ t, p t * x t)) (√(∑ t, p t * z₀ t))]

omit [Fintype A] in
/-- Averaging the single-slot remainder uses the same error mass at either
slot, as happens after choosing the hidden slot uniformly. -/
theorem grid_average_joint_remainder (w x z x₀ z₀ J L lam : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ 1) (hz₀ : ∀ t, 0 ≤ z₀ t ∧ z₀ t ≤ 1)
    {θ s sp : ℝ}
    (hspX : ∑ t, w t * x t = sp) (hspZ : ∑ t, w t * z t = sp)
    (hs : ∑ t, w t * z₀ t = s)
    (hlam : √(∑ t, w t * lam t ^ 2) ≤ θ)
    (hΔx : √(∑ t, w t * (x t - x₀ t) ^ 2) ≤ θ)
    (hΔz : √(∑ t, w t * (z t - z₀ t) ^ 2) ≤ θ)
    (hprod : ∑ t, w t * (x₀ t * z₀ t) ≤ s / 8)
    (hpt : ∀ t, z t - J t ≤ z t / 2 + |lam t| * z t + z t * x t + L t) :
    sp - (∑ t, w t * J t) ≤
      sp / 2 + θ * (2 * √sp + √s) + s / 8 + (∑ t, w t * L t) := by
  have hdev := grid_weighted_deviation_error w lam z hw hz hlam
  rw [hspZ] at hdev
  have hp := grid_weighted_two_error_replace w x z x₀ z₀ hw hx hz₀ hΔx hΔz
  rw [hspX, hs] at hp
  have hsimm : (∑ t, w t * (z t * x t)) = ∑ t, w t * (x t * z t) := by
    exact sum_congr rfl fun t _ => by rw [mul_comm (z t)]
  have hsum := sum_le_sum fun t (_ : t ∈ (univ : Finset T)) =>
    mul_le_mul_of_nonneg_left (hpt t) (hw t)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← mul_assoc, hspZ] at hsum
  simp only [mul_assoc] at hsum
  have hnorm : (∑ t, w t * (|lam t| * z t)) = ∑ t, w t * |lam t| * z t := by
    simp only [mul_assoc]
  have hzhalf : (∑ t, w t * (z t / 2)) = sp / 2 := by
    rw [← hspZ, sum_div]
    exact sum_congr rfl fun t _ => by rw [mul_div_assoc]
  rw [hzhalf, hsimm, hnorm] at hsum
  linarith only [hprod, hp, hdev, hsum,
    show θ * (2 * √sp + √s) = θ * (√sp + √s) + θ * √sp by ring]

omit [Fintype A] in
/-- Independent points square each table's base prediction error. Because
the chosen table's error is at most 1/8, the joint base mass is at most s/8. -/
theorem grid_base_error_product {I : Type} [Fintype I] (p : T → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : I → T → ℝ)
    (he : ∀ i, 0 ≤ ∑ x, p x * e i x)
    (hc : ∀ i, ∑ x, p x * e i x ≤ 1 / 8) :
    (∑ i, w i * ∑ x, ∑ z, (p x * p z) * (e i x * e i z)) ≤
      (∑ i, w i * ∑ x, p x * e i x) / 8 := by
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have h : (∑ x, ∑ z, (p x * p z) * (e i x * e i z)) = (∑ x, p x * e i x) ^ 2 := by
    rw [pow_two, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [h, pow_two, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((hc i).trans_eq (by norm_num)) (he i)

end Papers.LowTotalDegree.Grid
