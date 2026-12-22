module

public import Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate
import Mathlib.Tactic

/-! Average all active-variable commutator energies and all weighted
relator energies, then choose one nonzero cut with the manuscript's
rank-normalized bound. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseCutSelection

open Finset Matrix BaseSpectralLayer BaseSpectralCutEstimate BaseSchmidtMismatch
open scoped BigOperators Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A positive rank cut attains an energy/rank ratio no larger than the
bound on the normalized average. -/
theorem select_cut {q : n → ℝ} (T : Law q) (hq : ∑ i, q i = 1)
    (energy : Finset n → ℝ) (hEmpty : energy ∅ = 0) (E : ℝ)
    (hBound : (∑ S, T.mass S * energy S) ≤ E) :
    ∃ S, S.Nonempty ∧ energy S ≤ E * (S.card : ℝ) := by
  have hNorm : (∑ S, T.mass S * (S.card : ℝ)) = 1 := (T.sum_card).trans hq
  by_contra! hBad
  have hSome : ∃ S, 0 < T.mass S * (S.card : ℝ) := by
    by_contra! h
    have hh : (∑ S, T.mass S * (S.card : ℝ)) ≤ 0 := Finset.sum_nonpos fun S _ => h S
    linarith only [hNorm, hh]
  obtain ⟨S₀, hS₀⟩ := hSome
  have hcard₀ : 0 < (S₀.card : ℝ) := pos_of_mul_pos_right hS₀ (T.nonneg _)
  have hmass₀ : 0 < T.mass S₀ := pos_of_mul_pos_left hS₀ hcard₀.le
  have hne₀ : S₀.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard₀)
  have hlt : (∑ S, T.mass S * (E * S.card)) < ∑ S, T.mass S * energy S := by
    apply Finset.sum_lt_sum
    · intro S _
      apply mul_le_mul_of_nonneg_left _ (T.nonneg _)
      by_cases hn : S.Nonempty
      · exact (hBad S hn).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, hEmpty, Finset.card_empty, Nat.cast_zero,
          mul_zero]
    · exact ⟨S₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hBad S₀ hne₀) hmass₀⟩
  simp_rw [mul_left_comm (T.mass _) E, ← Finset.mul_sum, hNorm, mul_one] at hlt
  exact (not_lt_of_ge hBound) hlt

variable {V R : Type} [Fintype V] [Fintype R]

/-- Let u be the uniform weighted incidence error and L the largest relator
length. The manuscript's common cut bound is
(3 |V|u + |R|L^2u^2) times the positive rank. -/
theorem exists_common_cut (X : V → unitary (Matrix n n ℂ)) (M : R → Matrix n n ℂ)
    (lam : n → ℝ) (hnonneg : ∀ i, 0 ≤ lam i) (hnorm : ∑ i, lam i ^ 2 = 1)
    {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hComm : ∀ j, ‖(X j : Matrix n n ℂ) * weight lam - weight lam * X j‖ ≤ Real.sqrt 2 * u)
    (hRel : ∀ r, ‖M r * weight lam‖ ≤ L * u) :
    ∃ S : Finset n, S.Nonempty ∧
      ((∑ j, ‖(X j : Matrix n n ℂ) * cut S - cut S * X j‖ ^ 2) +
        ∑ r, ‖M r * cut S‖ ^ 2) ≤
        (3 * (Fintype.card V : ℝ) * u + (Fintype.card R : ℝ) * L ^ 2 * u ^ 2) * S.card := by
  obtain ⟨T⟩ := exists_law (fun i => lam i ^ 2) (fun i => sq_nonneg _)
  apply select_cut T hnorm
  · simp [cut_empty]
  · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset n))) (t := (Finset.univ : Finset V)),
      Finset.sum_comm (s := (Finset.univ : Finset (Finset n))) (t := (Finset.univ : Finset R))]
    have hCom (j : V) :
        (∑ S, T.mass S * ‖(X j : Matrix n n ℂ) * cut S - cut S * X j‖ ^ 2) ≤ 3 * u := by
      have h := average_commutator_le (X j) lam hnonneg hnorm T
      have h₂ : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      linarith only [h, hComm j, mul_le_mul_of_nonneg_right h₂ hu]
    have hR (r : R) : (∑ S, T.mass S * ‖M r * cut S‖ ^ 2) ≤ L ^ 2 * u ^ 2 := by
      rw [average_right_cut_sq, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL hu)).2 (hRel r)
    calc
      _ ≤ (∑ _ : V, 3 * u) + ∑ _ : R, L ^ 2 * u ^ 2 :=
        add_le_add (Finset.sum_le_sum fun j _ => hCom j)
          (Finset.sum_le_sum fun r _ => hR r)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

end Papers.LowTotalDegree.BCSHalting.BaseCutSelection
