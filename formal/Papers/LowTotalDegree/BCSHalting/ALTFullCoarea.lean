module

public import Papers.LowTotalDegree.BCSHalting.ALTCommonCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! Simultaneous coarea for Hermitian operators of either sign, with the
full dimension rather than an active-tail weight. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTFullCoarea

open Matrix ALTCommonCoarea ALTSpectralCoarea ALTHermitianCoarea ALTMatrixCoarea
open ALTNormalizedCoarea
open scoped Matrix.Norms.Frobenius

variable {J n k : Type} [Fintype J] [Fintype n] [DecidableEq n] [Fintype k]

theorem flat_total [DecidableEq J] (U : J → k → unitary (Matrix n n ℂ)) :
    (∑ x : (J × n) × (J × n), flatWeight U x) =
      (Fintype.card J : ℝ) * Fintype.card n * Fintype.card k := by
  rw [Fintype.sum_prod_type]
  simp only [flatWeight_row, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_mul]

theorem exists_full_diagonal_threshold (U : J → k → unitary (Matrix n n ℂ))
    (v : J → n → ℝ) (a b : ℝ) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b - a) * (∑ j, energy (U j) (BaseSpectralCutEstimate.cut (cut (v j) s))) ≤
        √((Fintype.card J : ℝ) * Fintype.card n * Fintype.card k) *
        √(∑ j, energy (U j) (BaseSchmidtMismatch.weight (v j))) := by
  classical
  let v' (x : J × n) := v x.1 x.2
  obtain ⟨s, hsa, hsb, h⟩ :=
    exists_threshold (flatWeight U) (weight_nonneg U) v' a b hab
  have hMass : activeMass (flatWeight U) v' a ≤
      (Fintype.card J : ℝ) * Fintype.card n * Fintype.card k := by
    rw [← flat_total U]
    unfold activeMass
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : a ≤ v' x.1 ∨ a ≤ v' x.2
    · rw [supportWeight, ite_eq_left hx]
    · simpa only [supportWeight, ite_eq_right hx] using weight_nonneg U x
  have hh := h.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMass) (Real.sqrt_nonneg _))
  rw [flat_cut, flat_energy] at hh
  exact ⟨s, hsa, hsb, hh⟩

theorem exists_full_hermitian_threshold (U : k → unitary (Matrix n n ℂ))
    (X : J → Matrix n n ℂ) (hX : ∀ j, (X j).IsHermitian)
    (a b : ℝ) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b-a) * (∑ j, energy U (spectralCut (hX j) s)) ≤
        √((Fintype.card J : ℝ) * Fintype.card n * Fintype.card k) *
        √(∑ j, energy U (X j)) := by
  let B (j : J) := (hX j).eigenvectorUnitary
  let v (j : J) := (hX j).eigenvalues
  obtain ⟨s, hsa, hsb, hs⟩ := exists_full_diagonal_threshold
    (fun j => pull (B j) U) v a b hab
  have hE (j : J) :
      energy U (X j) = energy (pull (B j) U) (BaseSchmidtMismatch.weight (v j)) := by
    have he : X j = basis (B j) (BaseSchmidtMismatch.weight (v j)) := (hX j).spectral_theorem
    rw [he, transported_energy]
  have hP (j : J) : energy U (spectralCut (hX j) s) =
      energy (pull (B j) U) (BaseSpectralCutEstimate.cut (cut (v j) s)) :=
    transported_energy (B j) U _
  exact ⟨s, hsa, hsb, by simpa only [hP, hE] using hs⟩

end Papers.LowTotalDegree.BCSHalting.ALTFullCoarea
