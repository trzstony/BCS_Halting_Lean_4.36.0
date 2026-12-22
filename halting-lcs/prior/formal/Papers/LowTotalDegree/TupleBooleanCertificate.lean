module

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Degree-controlled Boolean-cube certificates. The finite-grid Nullstellensatz
already gives the strongest bound needed for the five-prediction verifier: each
product of a certificate entry with its Boolean generator has degree no larger
than the original polynomial. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset MvPolynomial Cslib.BitString

variable {I F : Type*} [Field F]

/-- The sign convention used by the verifier is (X_i(1-X_i)). -/
noncomputable def booleanGenerator (i : I) : MvPolynomial I F := X i * (1 - X i)

theorem eval_booleanGenerator_cube (z : I → Bool) (i : I) :
    eval (bitPoint z) (booleanGenerator i : MvPolynomial I F) = 0 := by
  cases h : z i <;> simp [booleanGenerator, bitPoint, h]

theorem booleanGenerator_degree (i : I) :
    (booleanGenerator i : MvPolynomial I F).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  have h := (totalDegree_sub (1 : MvPolynomial I F) (X i)).trans
    (show max (1 : MvPolynomial I F).totalDegree (X i : MvPolynomial I F).totalDegree ≤ 1 by simp)
  rw [totalDegree_X]
  omega

variable [Fintype I]

/-- A polynomial vanishing on the Boolean cube has precisely the certificate
format required by the verifier, with degree no larger than that of the input. -/
theorem boolean_cube_certificate (p : MvPolynomial I F)
    (hp : ∀ z : I → Bool, eval (bitPoint z) p = 0) :
    ∃ c : I → MvPolynomial I F,
      (∀ i, (c i).totalDegree ≤ p.totalDegree) ∧
      (∀ i, (c i * booleanGenerator i).totalDegree ≤ p.totalDegree) ∧
      p = ∑ i, c i * booleanGenerator i := by
  classical
  let S : I → Finset F := fun _ => {0, 1}
  have hzero (x : I → F) (hx : ∀ i, x i ∈ S i) : eval x p = 0 := by
    let z : I → Bool := fun i => decide (x i = 1)
    have he : (bitPoint z : I → F) = x := by
      funext i
      rcases (by simpa [S] using hx i : x i = 0 ∨ x i = 1) with h | h <;> simp [bitPoint, z, h]
    simpa only [he] using hp z
  obtain ⟨h, hd, he⟩ := combinatorial_nullstellensatz_exists_linearCombination S
    (fun _ => insert_nonempty _ _) p hzero
  have hgen (i : I) :
      (∏ s ∈ S i, (X i - C s : MvPolynomial I F)) = -booleanGenerator i := by
    simp only [S]
    rw [prod_pair zero_ne_one, C_0, C_1, sub_zero, booleanGenerator]
    ring
  simp_rw [hgen] at hd he
  let c : I → MvPolynomial I F := fun i => -h i
  have hmul (i : I) : c i * booleanGenerator i = -booleanGenerator i * h i := by
    simp [c, mul_comm]
  have hc (i : I) : (c i * booleanGenerator i).totalDegree ≤ p.totalDegree := by
    rw [hmul]
    exact hd i
  have hG (i : I) : (booleanGenerator i : MvPolynomial I F) ≠ 0 := by
    refine mul_ne_zero (X_ne_zero i) ?_
    intro hz
    have hn := congrArg (eval (0 : I → F)) hz
    simp at hn
  refine ⟨c, fun i => ?_, hc, ?_⟩
  · by_cases hz : c i = 0
    · simp [hz]
    · have hi := hc i
      rw [totalDegree_mul_of_isDomain hz (hG i)] at hi
      omega
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at he
    rw [he]
    exact sum_congr rfl fun i _ => by rw [hmul, smul_eq_mul]; ring

end Papers.LowTotalDegree.Tuple
