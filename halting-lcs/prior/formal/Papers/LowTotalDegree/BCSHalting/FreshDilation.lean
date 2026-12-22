module

public import Papers.LowTotalDegree.BCSHalting.ConditionalVariance
public import Papers.LowTotalDegree.RevisedTensor.DilationError
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N H S Q A : Type*} [Fintype N] [Fintype H] [Fintype S] [Fintype Q] [Fintype A]

omit [Fintype S] [Fintype Q] [Fintype A] in
theorem fresh_rectSquare_sub (U V : Matrix H N ℂ) :
    rectSquare (U - V) = rectSquare U + rectSquare V - 2 * (Uᴴ * V).trace.re := by
  have he : Vᴴ * U = (Uᴴ * V)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hs : (Vᴴ * U).trace.re = (Uᴴ * V).trace.re := by
    simp only [he, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  simp only [rectSquare, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re, hs]
  ring

omit [Fintype S] [Fintype Q] [Fintype A] in
theorem fresh_dilation_exact [DecidableEq N] (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : Matrix H H ℂ) (hE : E.IsHermitian) (hE₂ : E * E = E)
    {X K : Matrix N N ℂ} (hX : X.IsHermitian) (hK : K.IsHermitian) :
    rectSquare (V * X * K - E * V * X) =
      (K * (X * X) * K).trace.re + (X * (Vᴴ * E * V) * X).trace.re -
        2 * (K * X * (Vᴴ * E * V) * X).trace.re := by
  rw [fresh_rectSquare_sub]
  have h₁ : (V * X * K)ᴴ * (V * X * K) = K * (X * X) * K := by
    simp only [Matrix.conjTranspose_mul, hX.eq, hK.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, one_mul]
  have h₂ : (E * V * X)ᴴ * (E * V * X) = X * (Vᴴ * E * V) * X := by
    simp only [Matrix.conjTranspose_mul, hX.eq, hE.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E E, hE₂]
  rw [rectSquare, rectSquare, h₁, h₂]
  simp only [Matrix.conjTranspose_mul, hX.eq, hK.eq, Matrix.mul_assoc]

set_option maxHeartbeats 450000 in
-- Expanding the two matrix norm terms requires nested finite trace sums.
theorem fresh_dilation_budget [DecidableEq N]
    (r : Q → S → ℝ) (p : Q → ℝ)
    (hr : ∀ x, ∑ b, r x b = p x) (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (V : S → Matrix H N ℂ) (hV : ∀ b, (V b)ᴴ * V b = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ b x a, (E b x a).IsHermitian)
    (hE₂ : ∀ b x a, E b x a * E b x a = E b x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ b, (r x b : ℂ) • ((V b)ᴴ * E b x a * V b) =
      (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ b, r x b * ∑ a,
      rectSquare (V b * X * CFC.sqrt (M x a) - E b x a * V b * X)) ≤
      2 * blockDefect p M X := by
  classical
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  have hk (x a) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hksq (x a) : K x a * K x a = M x a := CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hcycle (x a) : (K x a * (X * X) * K x a).trace.re = (X * M x a * X).trace.re := by
    rw [Matrix.trace_mul_comm (K x a * (X * X)), ← Matrix.mul_assoc, hksq,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (M x a * X) X]
    rw [Matrix.mul_assoc]
  have hlocal (x a) : (∑ b, r x b *
      rectSquare (V b * X * K x a - E b x a * V b * X)) =
        2 * (p x * (X * M x a * X).trace.re) -
          2 * (p x * (K x a * X * M x a * X).trace.re) := by
    simp only [fresh_dilation_exact _ (hV _) _ (hE _ _ _) (hE₂ _ _ _) hX (hk _ _),
      hcycle, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul, hr]
    have h₁ := weighted_sandwich_trace (r x) (fun b => (V b)ᴴ * E b x a * V b) X X
    have h₂ := weighted_sandwich_trace (r x) (fun b => (V b)ᴴ * E b x a * V b) (K x a * X) X
    rw [havg] at h₁ h₂
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at h₁ h₂
    rw [h₁]
    have hc : (∑ b, r x b * (2 * (K x a * X * ((V b)ᴴ * E b x a * V b) * X).trace.re)) =
        2 * (p x * (K x a * X * M x a * X).trace.re) := by
      rw [← h₂, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [hc]
    ring
  have hcompare (x a) :
      (X * M x a * X * M x a).trace.re ≤ (K x a * X * M x a * X).trace.re := by
    have hcap : (1 - M x a).PosSemidef := by
      have hh := sum_erase_add univ (M x) (mem_univ a)
      rw [(hM x).2] at hh
      rw [← hh, add_sub_cancel_right]
      exact Matrix.posSemidef_sum _ (fun b _ => (hM x).1 b)
    have hh := Comparison.re_trace_mul_nonneg (sqrt_effect_dominates ((hM x).1 a) hcap)
      (by simpa only [hX.eq] using ((hM x).1 a).conjTranspose_mul_mul_same X)
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hh
    rw [Matrix.trace_mul_comm (X * M x a * X)]
    simpa only [Matrix.mul_assoc] using hh
  have hmass (x : Q) : (∑ a, (X * M x a * X).trace.re) = hsSquare X := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      (hM x).2, Matrix.mul_one, hsSquare, hX.eq]
  calc
    _ = ∑ x, ∑ a, ∑ b, r x b *
        rectSquare (V b * X * K x a - E b x a * V b * X) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum]
      exact sum_comm
    _ ≤ ∑ x, ∑ a, (2 * (p x * (X * M x a * X).trace.re) -
        2 * (p x * (X * M x a * X * M x a).trace.re)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
      rw [hlocal]
      linarith only [mul_le_mul_of_nonneg_left (hcompare x a) (hp₀ x)]
    _ = _ := by
      simp only [sum_sub_distrib, ← Finset.mul_sum, hmass, ← Finset.sum_mul, hp, one_mul,
        blockDefect, hX.eq]
      ring

end Papers.LowTotalDegree.BCSHalting
