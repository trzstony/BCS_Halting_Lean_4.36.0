module

public import Papers.LowTotalDegree.RevisedTensor.DilationReplacement
import Mathlib.Tactic

/-! One- and two-point errors inside the common block dilation. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H J A B T : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype A] [Fintype B] [Fintype T]

/-- Left appendages with Gram mass capped by a scalar contribute at most
that scalar times the input squared norm. -/
theorem capped_left_gram [DecidableEq N] (Y : Matrix N J ℂ) (a : A → Matrix H N ℂ)
    (c : ℝ) (ha : ((c : ℂ) • (1 : Matrix N N ℂ) - ∑ i, (a i)ᴴ * a i).PosSemidef) :
    (∑ i, rectSquare (a i * Y)) ≤ c * rectSquare Y := by
  have h := (Complex.nonneg_iff.mp (ha.conjTranspose_mul_mul_same Y).trace_nonneg).1
  rw [left_gram_collapse]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [Matrix.mul_one] at h
  exact sub_nonneg.mp h

omit [Fintype J] in
/-- Summing unrestricted projections on the left collapses the first term of
the ordered-pair replacement. -/
theorem pair_error_first [DecidableEq H]
    (Z : A → Matrix H N ℂ) (F : B → Matrix H H ℂ)
    (hF : ∑ b, (F b)ᴴ * F b = 1) (X : Matrix N N ℂ) :
    (∑ a, ∑ b, rectSquare (F b * (Z a * X))) = ∑ a, rectSquare (Z a * X) := by
  refine sum_congr rfl fun a _ => ?_
  rw [left_gram_collapse, hF, Matrix.mul_one, rectSquare]

omit [Fintype J] in
/-- In the second ordered-pair term, after moving X past K, the K outcomes
on the right are complete and collapse. -/
theorem pair_error_commuted [DecidableEq N]
    (Z : B → Matrix H N ℂ) (K : A → Matrix N N ℂ)
    (hK : ∀ a, (K a).IsHermitian) (hsK : ∑ a, K a * K a = 1) (X : Matrix N N ℂ) :
    (∑ a, ∑ b, rectSquare ((Z b * X) * K a)) = ∑ b, rectSquare (Z b * X) := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have hs : (∑ a, (K a)ᴴ * K a) = 1 := by simpa only [(hK _).eq] using hsK
  nth_rw 1 [← show (fun a => rectSquare ((Z b * X) * (K a)ᴴ)) =
      (fun a => rectSquare ((Z b * X) * K a)) by funext a; rw [(hK a).eq]]
  rw [right_gram_collapse, hs, Matrix.mul_one, rectSquare_trace_output]

omit [Fintype J] in
/-- The cost of commuting X past the first point family is bounded using the
uniform Gram budget of the other point's dilation errors. -/
theorem pair_error_commutator [DecidableEq N]
    (Z : B → Matrix H N ℂ) (K : A → Matrix N N ℂ) (c : ℝ)
    (hZ : ((c : ℂ) • (1 : Matrix N N ℂ) - ∑ b, (Z b)ᴴ * Z b).PosSemidef)
    (X : Matrix N N ℂ) :
    (∑ a, ∑ b, rectSquare (Z b * (K a * X - X * K a))) ≤
      c * ∑ a, rectSquare (K a * X - X * K a) := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun a _ => capped_left_gram _ Z c hZ


omit [Fintype J] in
/-- Aggregate the three terms of the ordered-pair change without marginalizing
the coupled question law. -/
theorem pair_error_budget [DecidableEq N] [DecidableEq H]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (U : T → A → Matrix H N ℂ) (Z : T → B → Matrix H N ℂ)
    (F : T → B → Matrix H H ℂ) (K : T → A → Matrix N N ℂ)
    (hF : ∀ t, ∑ b, (F t b)ᴴ * F t b = 1)
    (hK : ∀ t a, (K t a).IsHermitian) (hsK : ∀ t, ∑ a, K t a * K t a = 1)
    (c : ℝ) (hZ : ∀ t, ((c : ℂ) • (1 : Matrix N N ℂ) -
      ∑ b, (Z t b)ᴴ * Z t b).PosSemidef)
    (X : Matrix N N ℂ) :
    √(∑ t, p t * ∑ a, ∑ b, rectSquare ((F t b * U t a + Z t b * K t a) * X)) ≤
      √(∑ t, p t * ∑ a, rectSquare (U t a * X)) +
      √(∑ t, p t * ∑ b, rectSquare (Z t b * X)) +
      √(c * ∑ t, p t * ∑ a, rectSquare (K t a * X - X * K t a)) := by
  let L (t : T) (ab : A × B) := F t ab.2 * (U t ab.1 * X)
  let M (t : T) (ab : A × B) := (Z t ab.2 * X) * K t ab.1
  let R (t : T) (ab : A × B) := Z t ab.2 * (K t ab.1 * X - X * K t ab.1)
  have hl (t : T) : (∑ ab, rectSquare (L t ab)) = ∑ a, rectSquare (U t a * X) := by
    simpa only [L, Fintype.sum_prod_type] using pair_error_first (U t) (F t) (hF t) X
  have hm (t : T) : (∑ ab, rectSquare (M t ab)) = ∑ b, rectSquare (Z t b * X) := by
    simpa only [M, Fintype.sum_prod_type] using
      pair_error_commuted (Z t) (K t) (hK t) (hsK t) X
  have hR : (∑ t, p t * ∑ ab, rectSquare (R t ab)) ≤
      c * ∑ t, p t * ∑ a, rectSquare (K t a * X - X * K t a) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_assoc, mul_comm c (p t), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [R, Fintype.sum_prod_type] using
        pair_error_commutator (Z t) (K t) c (hZ t) X) (hp t)
  have hf (t : T) (ab : A × B) :
      L t ab + M t ab + R t ab = (F t ab.2 * U t ab.1 + Z t ab.2 * K t ab.1) * X := by
    simp only [L, M, R, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have h₁ := rectSquare_weighted_triangle p hp (fun t ab => L t ab + M t ab) R
  have h₂ := rectSquare_weighted_triangle p hp L M
  simp only [hf, Fintype.sum_prod_type] at h₁
  have h₂' := add_le_add h₂ (Real.sqrt_le_sqrt hR)
  simp only [hl, hm, Fintype.sum_prod_type] at h₂'
  exact h₁.trans h₂'

end Papers.LowTotalDegree.RevisedTensor
