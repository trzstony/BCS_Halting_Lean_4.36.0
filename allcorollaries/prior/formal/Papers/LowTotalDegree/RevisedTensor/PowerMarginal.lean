module

public import Papers.LowTotalDegree.RevisedTensor.PowerPOVM
public import Papers.LowTotalDegree.RevisedTensor.MarginalModes
import Mathlib.Tactic

/-! Marginals of tensor answers only depend on the local question, even on
entangled conditional states. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {N Q A : Type*} [DecidableEq N]

def coordinateEffect (M : Q → A → Matrix N N ℂ) :
    (n : ℕ) → Fin n → Q → A → Matrix (PowerIndex N n) (PowerIndex N n) ℂ
  | 0, i, _, _ => i.elim0
  | n + 1, i, x, a => Fin.cases (M x a ⊗ₖ (1 : Matrix (PowerIndex N n) (PowerIndex N n) ℂ))
      (fun j => (1 : Matrix N N ℂ) ⊗ₖ coordinateEffect M n j x a) i

theorem indexEquiv_head {n : ℕ} (x : A × PowerIndex A n) :
    powerIndexEquiv A (n + 1) x 0 = x.1 := by
  rcases x with ⟨a, as⟩
  rfl

theorem indexEquiv_tail {n : ℕ} (x : A × PowerIndex A n) (i : Fin n) :
    powerIndexEquiv A (n + 1) x i.succ = powerIndexEquiv A n x.2 i := by
  rcases x with ⟨a, as⟩
  rfl

theorem masked_sum_eq [Fintype A] [DecidableEq A] {H : Type*} [AddCommMonoid H]
    (D : A → H) (a : A) : (∑ b, if b = a then D b else 0) = D a := by
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

theorem effectPower_coordinate [Finite N] [Fintype A] [DecidableEq A]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ) :
    ∀ (x : PowerIndex Q n) (i : Fin n) (a : A),
      (∑ b ∈ univ.filter (fun b : PowerIndex A n => powerIndexEquiv A n b i = a),
        effectPower M n x b) = coordinateEffect M n i (powerIndexEquiv Q n x i) a := by
  induction n with
  | zero =>
    intro x i
    exact Fin.elim0 i
  | succ n ih =>
    intro x i a
    refine Fin.cases ?_ (fun j => ?_) i
    · let D (b : A) := if b = a then M x.1 b else 0
      rw [Finset.sum_filter]
      change _ = M (powerIndexEquiv Q (n + 1) x 0) a ⊗ₖ 1
      rw [indexEquiv_head (A := Q) (n := n) x]
      calc
        _ = ∑ b : A × PowerIndex A n, D b.1 ⊗ₖ effectPower M n x.2 b.2 := by
          refine sum_congr rfl fun b _ => ?_
          rw [indexEquiv_head (A := A) (n := n) b]
          change (if b.1 = a then M x.1 b.1 ⊗ₖ effectPower M n x.2 b.2 else 0) = _
          by_cases h : b.1 = a <;> simp only [D, h, ite_true, ite_false, Matrix.zero_kronecker]
        _ = _ := by rw [sum_kronecker_prod, masked_sum_eq, (effectPower_povm M hM n x.2).2]
    · let D (b : PowerIndex A n) :=
        if powerIndexEquiv A n b j = a then effectPower M n x.2 b else 0
      rw [Finset.sum_filter]
      change _ = 1 ⊗ₖ coordinateEffect M n j (powerIndexEquiv Q (n + 1) x j.succ) a
      rw [indexEquiv_tail (A := Q) (n := n) x j]
      calc
        _ = ∑ b : A × PowerIndex A n, M x.1 b.1 ⊗ₖ D b.2 := by
          refine sum_congr rfl fun b _ => ?_
          rw [indexEquiv_tail (A := A) (n := n) b j]
          change (if powerIndexEquiv A n b.2 j = a
              then M x.1 b.1 ⊗ₖ effectPower M n x.2 b.2 else 0) = _
          by_cases h : powerIndexEquiv A n b.2 j = a <;>
            simp only [D, h, ite_true, ite_false, Matrix.kronecker_zero]
        _ = _ := by
          rw [sum_kronecker_prod, (hM x.1).2]
          congr 1
          rw [← ih x.2 j a, Finset.sum_filter]

end Papers.LowTotalDegree.RevisedTensor
