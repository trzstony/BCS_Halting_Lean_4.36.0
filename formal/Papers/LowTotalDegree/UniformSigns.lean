module

public import Papers.LowTotalDegree.TracialSignDecoding
public import Papers.LowTotalDegree.FirstEstimateTail
import Mathlib.Tactic

/-! Uniform Boolean functions have the exact sign orthogonality required in Proposition 4.2. -/

@[expose] public section

namespace Papers.LowTotalDegree.TracialSignDecoding

open Matrix Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Give every Boolean function on the alphabet the same probability. -/
noncomputable def uniformSignWeight (_w : C → Bool) : ℝ := 1 / Fintype.card (C → Bool)

lemma uniformSignWeight_nonneg (w : C → Bool) : 0 ≤ uniformSignWeight w := by
  unfold uniformSignWeight
  positivity

lemma uniformSignWeight_sum : ∑ w : C → Bool, uniformSignWeight w = 1 := by
  simp only [uniformSignWeight, sum_const, card_univ, nsmul_eq_mul]
  have h0 : (Fintype.card (C → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Flip the bit at a fixed letter, leaving all other values unchanged. -/
def flipAt (c : C) : (C → Bool) ≃ (C → Bool) where
  toFun w a := if a = c then !w a else w a
  invFun w a := if a = c then !w a else w a
  left_inv w := by
    funext a
    by_cases h : a = c <;> simp [h]
  right_inv w := by
    funext a
    by_cases h : a = c <;> simp [h]

/-- Opposite signs cancel in pairs when the two queried letters are distinct. -/
theorem uniformSignWeight_orthogonal (c d : C) :
    ∑ w : C → Bool, uniformSignWeight w * (signed (w c) * signed (w d)) =
      if c = d then 1 else 0 := by
  by_cases h : c = d
  · subst d
    have hsq (x : Bool) : signed x * signed x = 1 := by cases x <;> norm_num [signed]
    simp only [hsq, mul_one, ite_true, uniformSignWeight_sum]
  · let f (w : C → Bool) := uniformSignWeight w * (signed (w c) * signed (w d))
    have hn (x : Bool) : signed (!x) = -signed x := by cases x <;> norm_num [signed]
    have hflip (w : C → Bool) : f (flipAt c w) = -f w := by
      simp [f, flipAt, Ne.symm h, hn, uniformSignWeight]
    have hsum : (∑ w, f w) = -(∑ w, f w) := calc
      _ = ∑ w, f (flipAt c w) := (Equiv.sum_comp (flipAt c) f).symm
      _ = _ := by simp only [hflip, sum_neg_distrib]
    simp only [h, ite_false]
    change (∑ w, f w) = 0
    linarith

/-- The one-bit test of two symbols has exactly half their original mismatch probability. -/
lemma uniformSignWeight_mismatch (c d : C) :
    ∑ w : C → Bool, uniformSignWeight w * mismatch (w c) (w d) = mismatch c d / 2 := by
  by_cases h : c = d
  · subst d
    simp [mismatch]
  simpa only [signDist, mismatch, h, ite_false] using
    (signDist_orthogonal uniformSignWeight uniformSignWeight_sum (fun c w => w c)
      uniformSignWeight_orthogonal h)

/-- On an arbitrary normalized coefficient matrix, the uniform sign test is exactly half the
symbol error. Neither Alice's nor Bob's POVM needs to be projective for this identity. -/
lemma uniform_sign_loss_eq_half {D : ℕ} {G : Type*} [Fintype G]
    (X : Matrix (Fin D) (Fin D) ℂ) (hX : (X * X).trace.re = 1) (M : G → Matrix (Fin D) (Fin D) ℂ)
    (N : C → Matrix (Fin D) (Fin D) ℂ) (tag : G → C) :
    ∑ σ : C → Bool, uniformSignWeight σ * FirstEstimateTail.signLoss X
      (TracialSpectral.aliceSign M (fun g (_ : Unit) => tag g) (fun σ c => signed (σ c)) () σ)
      (TracialSpectral.aliceSign N (fun c (_ : Unit) => c) (fun σ c => signed (σ c)) () σ) =
      Comparison.dsq X (Merge.group (fun (_ : Unit) => tag) M ()) N / 2 := by
  let A (σ : C → Bool) := TracialSpectral.aliceSign M (fun g (_ : Unit) => tag g)
    (fun σ c => signed (σ c)) () σ
  let B (σ : C → Bool) := TracialSpectral.aliceSign N (fun c (_ : Unit) => c)
    (fun σ c => signed (σ c)) () σ
  let F (g : G) (c : C) := (M g * X * N c * X).trace.re
  have hc (σ : C → Bool) :
      (A σ * X * B σ * X).trace.re =
        ∑ g, ∑ c, (signed (σ (tag g)) * signed (σ c)) * F g c := by
    simp only [A, B, TracialSpectral.aliceSign, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_sum, Complex.re_sum, trace_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, F]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun c _ => by
      rw [mul_comm (signed (σ c)) (signed (σ (tag g)))]
  have hm : ∑ σ, uniformSignWeight σ * (A σ * X * B σ * X).trace.re =
      ∑ c, (Merge.group (fun (_ : Unit) => tag) M () c * X * N c * X).trace.re := by
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ g, ∑ c, ∑ σ : C → Bool,
          uniformSignWeight σ * ((signed (σ (tag g)) * signed (σ c)) * F g c) :=
        sum_congr rfl fun g _ => sum_comm
      _ = ∑ g, ∑ c, (if tag g = c then 1 else 0) * F g c := by
        refine sum_congr rfl fun g _ => sum_congr rfl fun c _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [show (∑ σ : C → Bool, uniformSignWeight σ * signed (σ (tag g)) * signed (σ c)) =
          (if tag g = c then 1 else 0) by
          simpa only [mul_assoc] using uniformSignWeight_orthogonal (tag g) c]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Merge.group, Finset.sum_mul, trace_sum, Complex.re_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [Finset.sum_filter]
        exact sum_congr rfl fun g _ => by by_cases h : tag g = c <;> simp [h, F]
  change ∑ σ, uniformSignWeight σ * FirstEstimateTail.signLoss X (A σ) (B σ) = _
  simp only [FirstEstimateTail.signLoss, ← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_one,
    sum_sub_distrib, uniformSignWeight_sum, hm, Comparison.dsq, hX]

end Papers.LowTotalDegree.TracialSignDecoding
