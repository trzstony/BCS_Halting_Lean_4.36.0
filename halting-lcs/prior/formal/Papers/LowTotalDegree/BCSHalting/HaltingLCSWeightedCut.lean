module

public import Papers.LowTotalDegree.BCSHalting.BaseCutSelection
import Mathlib.Tactic

/-! The weighted version of the common spectral cut, using the same
finite threshold law and requiring no lower bound on any row mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedCut

open Matrix Finset BaseSpectralLayer BaseSpectralCutEstimate BaseSchmidtMismatch
open scoped BigOperators Matrix.Norms.Frobenius

variable {n I R : Type} [Fintype n] [DecidableEq n] [Fintype I] [Fintype R]

/-- A common cut for the relator and incidence laws. The weights need not
be uniform, strictly positive, or separately normalized: they may count
all three slots and all four relators of each weighted row. -/
theorem exists_weighted_common_cut
    (X : I → unitary (Matrix n n ℂ)) (M : R → Matrix n n ℂ)
    (p : I → ℝ) (q : R → ℝ) (hp : ∀ i, 0 ≤ p i)
    (lam : n → ℝ) (hLam : ∀ j, 0 ≤ lam j) (hnorm : ∑ j, lam j ^ 2 = 1)
    (A B : ℝ)
    (hA : (∑ r, q r * ‖M r * weight lam‖ ^ 2) ≤ A)
    (hB : (∑ i, p i * ‖(X i : Matrix n n ℂ) * weight lam - weight lam * X i‖) ≤ B) :
    ∃ S : Finset n, S.Nonempty ∧
      ((∑ r, q r * ‖M r * cut S‖ ^ 2) +
        ∑ i, p i * ‖(X i : Matrix n n ℂ) * cut S - cut S * X i‖ ^ 2) ≤
        (A + 2 * B) * (S.card : ℝ) := by
  obtain ⟨T⟩ := exists_law (fun i => lam i ^ 2) (fun i => sq_nonneg _)
  apply BaseCutSelection.select_cut T hnorm
  · simp [cut_empty]
  · have swap {J : Type} [Fintype J] (p' : J → ℝ) (f : Finset n → J → ℝ) :
        (∑ S, T.mass S * ∑ j, p' j * f S j) =
          ∑ j, p' j * (∑ S, T.mass S * f S j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _
    rw [show (∑ S, T.mass S *
        ((∑ r, q r * ‖M r * cut S‖ ^ 2) +
         ∑ i, p i * ‖(X i : Matrix n n ℂ) * cut S - cut S * X i‖ ^ 2)) =
        (∑ S, T.mass S * ∑ r, q r * ‖M r * cut S‖ ^ 2) +
          (∑ S, T.mass S * ∑ i, p i * ‖(X i : Matrix n n ℂ) * cut S - cut S * X i‖ ^ 2) by
      simp only [mul_add, Finset.sum_add_distrib]]
    rw [swap, swap]
    simp_rw [average_right_cut_sq]
    apply add_le_add hA
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ =>
      mul_le_mul_of_nonneg_left (average_commutator_le (X i) lam hLam hnorm T) (hp i)
    simp_rw [mul_left_comm (p _) 2, ← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left hB (by norm_num))

/-- The manuscript's three-incidence/four-relator budget. Error is never
divided by a row mass. The two Schmidt mismatch moments are explicit
premises, as are the local telescoping and commutator estimates. -/
theorem select_row_budget (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : I → Fin 3 → unitary (Matrix n n ℂ))
    (M : I → Fin 4 → Matrix n n ℂ) (e : I → Fin 3 → ℝ)
    (lam : n → ℝ) (hLam : ∀ j, 0 ≤ lam j) (hnorm : ∑ j, lam j ^ 2 = 1) (η : ℝ)
    (hFirst : (∑ i, p i * ∑ j, e i j) ≤ 6 * Real.sqrt η)
    (hSecond : (∑ i, p i * ∑ j, e i j ^ 2) ≤ 12 * η)
    (hRel : ∀ i r, ‖M i r * weight lam‖ ^ 2 ≤ 16 * ∑ j, e i j ^ 2)
    (hComm : ∀ i j,
      ‖(X i j : Matrix n n ℂ) * weight lam - weight lam * X i j‖ ≤ Real.sqrt 2 * e i j) :
    ∃ S : Finset n, S.Nonempty ∧
      (∑ i, p i * ((∑ r, ‖M i r * cut S‖ ^ 2) +
        ∑ j, ‖(X i j : Matrix n n ℂ) * cut S - cut S * X i j‖ ^ 2)) ≤
        (768 * η + 12 * Real.sqrt (2 * η)) * (S.card : ℝ) := by
  have hA : (∑ i, p i * ∑ r, ‖M i r * weight lam‖ ^ 2) ≤ 768 * η := by
    calc
      _ ≤ ∑ i, p i * ∑ _ : Fin 4, 16 * ∑ j, e i j ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hRel i r) (hp i)
      _ = 64 * (∑ i, p i * ∑ j, e i j ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by linarith only [hSecond]
  have hB : (∑ i, p i * ∑ j,
      ‖(X i j : Matrix n n ℂ) * weight lam - weight lam * X i j‖) ≤
      6 * Real.sqrt (2 * η) := by
    calc
      _ ≤ ∑ i, p i * ∑ j, Real.sqrt 2 * e i j :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hComm i j) (hp i)
      _ = Real.sqrt 2 * (∑ i, p i * ∑ j, e i j) := by
        simp only [← Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_left_comm]
        exact mul_le_mul_of_nonneg_left hFirst (Real.sqrt_nonneg _)
  have eqA : (∑ a : I × Fin 4, p a.1 * ‖M a.1 a.2 * weight lam‖ ^ 2) =
      ∑ i, p i * ∑ r, ‖M i r * weight lam‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have eqB : (∑ a : I × Fin 3, p a.1 *
      ‖(X a.1 a.2 : Matrix n n ℂ) * weight lam - weight lam * X a.1 a.2‖) =
      ∑ i, p i * ∑ j, ‖(X i j : Matrix n n ℂ) * weight lam - weight lam * X i j‖ := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  obtain ⟨S, hS, he⟩ := exists_weighted_common_cut
    (fun a : I × Fin 3 => X a.1 a.2) (fun a : I × Fin 4 => M a.1 a.2)
    (fun a => p a.1) (fun a => p a.1) (fun a => hp a.1)
    lam hLam hnorm _ _ (eqA.trans_le hA) (eqB.trans_le hB)
  refine ⟨S, hS, ?_⟩
  simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_add_distrib,
    ← mul_add, ← mul_assoc, show (2 : ℝ) * 6 = 12 by norm_num] using he

end Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedCut
