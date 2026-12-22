module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventCoverage
public import Papers.LowTotalDegree.BCSHalting.ALTResolventIncrementEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTNormalizedCoarea
import Mathlib.Tactic

/-! Normalized energy, overlap, and trace budgets for the family of positive
resolvent increments, with the initial projection distinguished. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventFamily

open Matrix Finset ALTTraceCoverage ALTSpectralRankTrace ALTHermitianCoarea
open ALTNormalizedCoarea ALTPositiveResolventSteps ALTResolventBoundarySymmetry ALTResolventCoverage
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

local notation "Mat" => Matrix n n ℂ
local notation "D" => sequenceIncrement
local notation "comm" => ALTResolventAlgebra.commutator

theorem normalizedEnergy_nonneg (U : k → unitary Mat) (A : Mat) :
    0 ≤ normalizedEnergy U A := by
  unfold normalizedEnergy denom ALTMatrixCoarea.energy
  positivity

omit [DecidableEq n] in
theorem normalizedTrace_eq (A : Mat) :
    normalizedTrace A = traceR A / Fintype.card n := rfl

omit [DecidableEq n] in
theorem traceR_sum {j : Type} [Fintype j] (A : j → Mat) :
    traceR (∑ i, A i) = ∑ i, traceR (A i) := by
  simp only [traceR, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq n] in
theorem normalizedTrace_sum {j : Type} [Fintype j] (A : j → Mat) :
    normalizedTrace (∑ i, A i) = ∑ i, normalizedTrace (A i) := by
  simp only [normalizedTrace_eq, traceR_sum, Finset.sum_div]

theorem normalizedTrace_one [Nonempty n] : normalizedTrace (1 : Mat) = 1 := by
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [normalizedTrace, hd]

omit [DecidableEq n] in
theorem normalizedTrace_nonneg (A : Mat) (hA : A.PosSemidef) :
    0 ≤ normalizedTrace A := by
  exact div_nonneg (Complex.nonneg_iff.mp hA.trace_nonneg).1 (by positivity)

omit [DecidableEq n] in
theorem normalizedTrace_mul_left_mono (P A B : Mat) (hP : P.PosSemidef) (h : A ≤ B) :
    normalizedTrace (P * A) ≤ normalizedTrace (P * B) :=
  div_le_div_of_nonneg_right (traceR_left_mono _ _ _ hP h) (by positivity)

omit [DecidableEq n] in
theorem normalizedTrace_smul (c : ℝ) (A : Mat) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp only [normalizedTrace, Matrix.trace_smul, Complex.smul_re]
  exact mul_div_assoc _ _ _

omit [DecidableEq n] in
theorem normalizedTrace_mono (A B : Mat) (h : A ≤ B) : normalizedTrace A ≤ normalizedTrace B :=
  div_le_div_of_nonneg_right (ALTResolventOverlap.trace_mono_real h) (by positivity)

theorem normalizedEnergy_increment_family (lam : ℝ) (hL : 0 < lam) (hL' : lam ≤ 1) (m : ℕ)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i)
    (U : k → unitary Mat) :
    (∑ i : Fin m, normalizedEnergy U (D lam F (i.val + 1))) ≤
      (5288 / lam ^ 4) * (∑ i : Fin (m + 1), normalizedEnergy U (F i.val)) := by
  have h (g : k) := ALTResolventIncrementEnergy.increment_family_energy lam hL hL' (m + 1)
    F hF hF₂ (U g)
  have hF' (g : k) :
      (∑ i : Fin (m + 1), ‖comm (U g : Mat) (D lam F i.val)‖ ^ 2) ≤
        (5288 / lam ^ 4) * ∑ i : Fin (m + 1), ‖comm (U g : Mat) (F i.val)‖ ^ 2 := by
    simpa only [← Fin.sum_univ_eq_sum_range, sequenceIncrement] using h g
  have hSm (g : k) :
      (∑ i : Fin m, ‖comm (U g : Mat) (D lam F (i.val + 1))‖ ^ 2) ≤
        (∑ i : Fin (m + 1), ‖comm (U g : Mat) (D lam F i.val)‖ ^ 2) := by
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hAll := Finset.sum_le_sum (s := Finset.univ) (fun g _ => (hSm g).trans (hF' g))
  simp only [← Finset.mul_sum] at hAll
  conv_lhs at hAll => rw [Finset.sum_comm]
  conv_rhs at hAll => rw [Finset.sum_comm]
  simp only [normalizedEnergy, ALTMatrixCoarea.energy, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hAll (by unfold denom; positivity)

theorem increment_family_trace [Nonempty n] (lam : ℝ) (hL : 0 < lam) (F : ℕ → Mat)
    (hF : ∀ i, (F i).PosSemidef) (m : ℕ) :
    (∑ i : Fin m, normalizedTrace (D lam F (i.val + 1))) ≤ 1 := by
  rw [← normalizedTrace_sum]
  apply (normalizedTrace_mono _ _ ?_).trans_eq normalizedTrace_one
  have hh := sum_increments_le_one lam hL F hF (m + 1)
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hh
  exact (le_add_of_nonneg_left (sequenceIncrement_bounds lam hL F hF 0).1).trans hh

theorem threshold_overlap (lam : ℝ) (hL : 0 < lam) (s : ℝ) (hs : 0 < s)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i)
    (i : ℕ) :
    let S := prefixSum F i
    let hD := Matrix.nonneg_iff_posSemidef.mp (sequenceIncrement_bounds lam hL F hF i).1
    normalizedTrace (S * S * spectralCut hD.isHermitian s) ≤
      (s⁻¹ * lam) * normalizedTrace (F i) := by
  intro S hD
  have hS := prefixSum_pos F hF i
  have hS' : (S * S).PosSemidef := by
    have hH : Sᴴ = S := hS.isHermitian.eq
    simpa only [hH] using Matrix.posSemidef_conjTranspose_mul_self S
  have hT := normalizedTrace_mul_left_mono (S * S) _ _ hS'
    (ALTSpectralCutOrder.spectralCut_le_scaled _ hD s hs)
  rw [mul_smul_comm, normalizedTrace_smul] at hT
  exact hT.trans ((mul_le_mul_of_nonneg_left (ALTResolventOverlap.overlap_trace_bound lam hL S
    (F i) hS (hF i) (hF₂ i)) (inv_nonneg.mpr hs.le)).trans_eq (by ring))

end Papers.LowTotalDegree.BCSHalting.ALTResolventFamily
