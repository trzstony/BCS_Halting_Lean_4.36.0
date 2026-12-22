module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

/-! Algebraic update and exact telescoping of the resolvent differences
used for the actual projection-family construction in ALT §3. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventDifference

section Ring
variable {R : Type} [Ring R]

theorem woodbury_idempotent (A D E f C : R) (hAD : A * D = 1) (hE : E * (A + f) = 1)
    (hf : f * f = f) (hC : (1 + f * D * f) * C = 1) :
    D - E = D * f * C * f * D := by
  let W := D - D * f * C * f * D
  have hF : (A + f) * D * f = f * (1 + f * D * f) := by
    calc
      _ = (A * D + f * D) * f := by rw [add_mul]
      _ = f + f * D * f := by rw [hAD, add_mul, one_mul]
      _ = _ := by rw [mul_add, mul_one, ← mul_assoc f (f * D) f, ← mul_assoc f f D, hf]
  have hW : (A + f) * W = 1 := by
    unfold W
    calc
      _ = ((A + f) * D) - ((A + f) * D * f) * C * f * D := by noncomm_ring
      _ = ((A + f) * D) - f * ((1 + f * D * f) * C) * f * D := by
        rw [hF, mul_assoc f (1 + f * D * f) C]
      _ = 1 := by rw [hC, mul_one, hf, add_mul, hAD]; abel
  have hEW : E = W := by
    rw [← mul_one E, ← hW, ← mul_assoc, hE, one_mul]
  rw [hEW]
  unfold W
  abel

theorem telescope (D : ℕ → R) (m : ℕ) :
    (∑ i ∈ Finset.range m, (D i - D (i + 1))) = D 0 - D m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; abel

end Ring

end Papers.LowTotalDegree.BCSHalting.ALTResolventDifference
