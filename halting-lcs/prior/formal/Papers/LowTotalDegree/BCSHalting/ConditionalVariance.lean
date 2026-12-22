module

public import Papers.LowTotalDegree.BCSHalting.AbstentionOverlap
public import Papers.LowTotalDegree.RevisedTensor.OneSidedCheck
import Mathlib.Tactic

/-! The second-moment bound for averaging block effects at a point. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder

variable {N S Q A : Type*} [Fintype N] [Fintype S] [Fintype Q] [Fintype A]

omit [Fintype S] [Fintype Q] [Fintype A] in
theorem trace_point_sharpness {X M : Matrix N N ℂ} (hX : X.IsHermitian) (hM : M.IsHermitian) :
    (X * M * X * M).trace.re ≤ (X * (M * M) * X).trace.re := by
  have he := rectSquare_sub_trace (M * X) (X * M)
  have hm : rectSquare (M * X) = (X * (M * M) * X).trace.re := by
    simp only [rectSquare, Matrix.conjTranspose_mul, hM.eq, hX.eq, Matrix.mul_assoc]
  have hn : rectSquare (X * M) = rectSquare (M * X) := by
    have hd := rectSquare_adjoint (M * X)
    rwa [Matrix.conjTranspose_mul, hM.eq, hX.eq] at hd
  have hcross : (((M * X)ᴴ * (X * M)).trace).re = (X * M * X * M).trace.re := by
    simp only [Matrix.conjTranspose_mul, hM.eq, hX.eq, Matrix.mul_assoc]
  rw [hn, hm, hcross] at he
  have h := hsSquare_nonneg (M * X - X * M)
  change 0 ≤ rectSquare (M * X - X * M) at h
  linarith only [he, h]

set_option maxHeartbeats 350000 in
-- The pointwise identity moves finite weighted sums through several matrix products.
theorem conditional_operator_variance [DecidableEq N]
    (r : Q → S → ℝ) (p : Q → ℝ)
    (hr : ∀ x s, 0 ≤ r x s) (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hweight : ∀ x, ∑ s, r x s = p x)
    (B : S → Q → A → Matrix N N ℂ) (M : Q → A → Matrix N N ℂ)
    (hB₀ : ∀ s x a, (B s x a).PosSemidef) (hB₁ : ∀ s x a, (1 - B s x a).PosSemidef)
    (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ s, (r x s : ℂ) • B s x a = (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a, rectSquare ((B s x a - M x a) * X)) ≤
      blockDefect p M X := by
  have hsq {D : Matrix N N ℂ} (hD : D.IsHermitian) :
      rectSquare (D * X) = (X * (D * D) * X).trace.re := by
    simp only [rectSquare, Matrix.conjTranspose_mul, hD.eq, hX.eq, Matrix.mul_assoc]
  have hlocal (x : Q) (a : A) :
      (∑ s, r x s * rectSquare ((B s x a - M x a) * X)) ≤
        p x * ((X * M x a * X).trace.re - (X * M x a * X * M x a).trace.re) := by
    let E := M x a
    have hE : E.IsHermitian := ((hM x).1 a).isHermitian
    have hbound (s : S) :
        (X * (B s x a * B s x a) * X).trace.re ≤ (X * B s x a * X).trace.re := by
      have hn := (effect_square_le (hB₀ s x a) (hB₁ s x a)).conjTranspose_mul_mul_same X
      have ht := (Complex.nonneg_iff.mp hn.trace_nonneg).1
      simpa only [hX.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
        sub_nonneg] using ht
    have heq (s : S) : rectSquare ((B s x a - E) * X) =
        (X * (B s x a * B s x a) * X).trace.re +
          (X * (E * E) * X).trace.re - 2 * (X * B s x a * (E * X)).trace.re := by
      rw [Matrix.sub_mul, rectSquare_sub_trace, hsq (hB₀ s x a).isHermitian, hsq hE]
      simp only [Matrix.conjTranspose_mul, hX.eq, (hB₀ s x a).isHermitian.eq]
    change (∑ s, r x s * rectSquare ((B s x a - E) * X)) ≤ _
    simp only [heq, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
      ← Finset.sum_mul]
    have hsnd := weighted_sandwich_trace (r x) (fun s => B s x a) X X
    have hmix := weighted_sandwich_trace (r x) (fun s => B s x a) X (E * X)
    rw [havg] at hsnd hmix
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] at hsnd hmix
    have hcross :
        (∑ s, r x s * (2 * (X * B s x a * (E * X)).trace.re)) =
          2 * (p x * (X * (E * E) * X).trace.re) := by
      calc
        _ = 2 * ∑ s, r x s * (X * B s x a * (E * X)).trace.re := by
          rw [mul_sum]
          refine sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hmix]; simp only [E, Matrix.mul_assoc]
    rw [hcross]
    have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset S)) =>
      mul_le_mul_of_nonneg_left (hbound s) (hr x s)
    rw [hsnd] at hsum
    have hsharp := mul_le_mul_of_nonneg_left (trace_point_sharpness hX hE) (hp x)
    rw [hweight]
    linarith only [hsum, hsharp]
  have hmass (x : Q) : (∑ a, (X * M x a * X).trace.re) = hsSquare X := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
      (hM x).2, Matrix.mul_one, hsSquare, hX.eq]
  calc
    _ = ∑ x, ∑ a, ∑ s, r x s * rectSquare ((B s x a - M x a) * X) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ x, ∑ a,
      p x * ((X * M x a * X).trace.re - (X * M x a * X * M x a).trace.re) :=
        sum_le_sum fun x _ => sum_le_sum fun a _ => hlocal x a
    _ = _ := by
      simp only [blockDefect, hX.eq, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass,
        ← Finset.sum_mul, hp₁, one_mul]

end Papers.LowTotalDegree.BCSHalting
