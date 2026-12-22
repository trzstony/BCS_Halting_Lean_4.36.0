module

public import Papers.LowTotalDegree.BCSHalting.VerifierPerfectIncidence
public import Papers.LowTotalDegree.BCSHalting.BaseSpectral
import Mathlib.Tactic

/-! For the real ternary verifier, exact incidence orthogonality forces the
three binary-observable reflections to commute and satisfy the row product. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidence

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open VerifierPerfectIncidence BaseSpectral Finset
open scoped BigOperators

variable {V : Type} {m : ℕ}
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def reflection (Q : POVM Bool (Fin m)) : M m := Q.effect false - Q.effect true

private theorem sum_bit (Q : POVM Bool (Fin m)) : Q.effect false + Q.effect true = 1 := by
  have h := Q.complete
  rw [Fintype.sum_bool] at h
  exact (add_comm _ _).trans h

private theorem bit_effect_on_row (Q : V → POVM Bool (Fin m)) (e : Equation V)
    (P : POVM Answer (Fin m)) (h : ∀ i a b, parity3 a ≠ e.2 ∨ responseAtSlot a i ≠ b →
      (Q (e.1 i)).effect b * P.effect a = 0) (i : Fin 3) (a : Answer) :
    reflection (Q (e.1 i)) * P.effect a = sign (responseAtSlot a i) • P.effect a := by
  have hz : (Q (e.1 i)).effect (!responseAtSlot a i) * P.effect a = 0 :=
    h i a _ (.inr (by cases responseAtSlot a i <;> decide))
  have hs := congrArg (· * P.effect a) (sum_bit (Q (e.1 i)))
  rw [add_mul, one_mul] at hs
  rw [reflection, sub_mul]
  cases hn : responseAtSlot a i
  · simp only [hn, Bool.not_false] at hz
    rw [hz, add_zero] at hs
    rw [hs, hz, sub_zero]
    simp [sign]
  · simp only [hn, Bool.not_true] at hz
    rw [hz, zero_add] at hs
    rw [hz, hs, zero_sub]
    simp [sign]

private theorem illegal_effect (Q : V → POVM Bool (Fin m)) (e : Equation V)
    (P : POVM Answer (Fin m)) (h : ∀ i a b, parity3 a ≠ e.2 ∨ responseAtSlot a i ≠ b →
      (Q (e.1 i)).effect b * P.effect a = 0) (a : Answer) (ha : parity3 a ≠ e.2) :
    P.effect a = 0 := by
  have hs := congrArg (· * P.effect a) (sum_bit (Q (e.1 0)))
  rw [add_mul, one_mul, h 0 a false (.inl ha), h 0 a true (.inl ha), add_zero] at hs
  exact hs.symm

private theorem eq_of_on_row (P : POVM Answer (Fin m)) (A B : M m)
    (h : ∀ a, A * P.effect a = B * P.effect a) : A = B := by
  have hs : A * (∑ a, P.effect a) = B * (∑ a, P.effect a) := by
    rw [Matrix.mul_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => h a
  simpa only [P.complete, mul_one] using hs

private theorem sign_sq (b : Bool) : sign b * sign b = (1 : ℂ) := by cases b <;> simp [sign]

private theorem sign_parity (a : Answer) :
    sign (responseAtSlot a 0) * (sign (responseAtSlot a 1) * sign (responseAtSlot a 2)) =
      sign (parity3 a) := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [responseAtSlot, parity3, sign]

theorem incidence_row (Q : V → POVM Bool (Fin m)) (e : Equation V) (hR : HasRow Q e) :
    let X := fun i => reflection (Q (e.1 i))
    (∀ i, X i * X i = 1) ∧
    (∀ i j, Commute (X i) (X j)) ∧
      X 0 * (X 1 * X 2) = sign e.2 • 1 := by
  obtain ⟨P,h⟩ := hR
  let X := fun i => reflection (Q (e.1 i))
  have ha (i : Fin 3) (a : Answer) : X i * P.effect a =
      sign (responseAtSlot a i) • P.effect a := bit_effect_on_row Q e P h i a
  change (∀ i, X i * X i = 1) ∧ (∀ i j, Commute (X i) (X j)) ∧
    X 0 * (X 1 * X 2) = sign e.2 • 1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply eq_of_on_row P
    intro a
    rw [mul_assoc, ha, mul_smul_comm, ha, smul_smul, sign_sq, one_smul, one_mul]
  · intro i j
    change X i * X j = X j * X i
    apply eq_of_on_row P
    intro a
    simp only [mul_assoc, ha, mul_smul_comm, smul_smul]
    rw [mul_comm (sign (responseAtSlot a i))]
  · apply eq_of_on_row P
    intro a
    by_cases hb : parity3 a = e.2
    · simp only [mul_assoc, ha, mul_smul_comm, smul_smul, smul_mul_assoc, one_mul]
      rw [← hb, ← sign_parity]
      congr 1
      ring
    · simp only [illegal_effect Q e P h a hb, mul_zero]

end Papers.LowTotalDegree.BCSHalting.NonhyperlinearIncidence
