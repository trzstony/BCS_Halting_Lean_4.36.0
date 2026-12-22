module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Signed-mass coalescing and normalization for the folded XOR verifier.
Zero-mass folded triples automatically receive probability zero. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNormalize

open Finset

variable {T Q : Type} [Fintype T] [Fintype Q] [DecidableEq Q]

/-- Sum the weighted signs of all raw strings which produce one folded question. -/
noncomputable def signedMass (fold : T → Q) (w σ : T → ℝ) (q : Q) : ℝ :=
  ∑ t, if fold t = q then w t * σ t else 0

/-- Total absolute mass of the coalesced signed distribution. -/
noncomputable def totalAbs (fold : T → Q) (w σ : T → ℝ) : ℝ :=
  ∑ q, |signedMass fold w σ q|

/-- Probability of a folded question after cancellation and normalization. -/
noncomputable def foldedWeight (fold : T → Q) (w σ : T → ℝ) (q : Q) : ℝ :=
  |signedMass fold w σ q| / totalAbs fold w σ

/-- Sign of the signed mass; the choice at discarded zero masses is immaterial. -/
noncomputable def foldedSign (fold : T → Q) (w σ : T → ℝ) (q : Q) : ℝ :=
  if 0 ≤ signedMass fold w σ q then 1 else -1

theorem foldedWeight_nonneg (fold : T → Q) (w σ : T → ℝ) (q : Q) :
    0 ≤ foldedWeight fold w σ q :=
  div_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem foldedWeight_normalized (fold : T → Q) (w σ : T → ℝ)
    (hZ : 0 < totalAbs fold w σ) : ∑ q, foldedWeight fold w σ q = 1 := by
  simp only [foldedWeight, ← sum_div, ← totalAbs.eq_def, div_self hZ.ne']

theorem foldedWeight_mul_sign (fold : T → Q) (w σ : T → ℝ) (q : Q) :
    foldedWeight fold w σ q * foldedSign fold w σ q =
      signedMass fold w σ q / totalAbs fold w σ := by
  unfold foldedWeight foldedSign
  split_ifs with h
  · rw [abs_of_nonneg h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

/-- Coalescing preserves the signed numerator for any correlator depending
only on the displayed questions. -/
theorem signedMass_pairing (fold : T → Q) (w σ : T → ℝ) (corr : Q → ℝ) :
    ∑ q, signedMass fold w σ q * corr q = ∑ t, w t * σ t * corr (fold t) := by
  simp only [signedMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Normalized bias is exactly raw bias divided by the retained absolute mass. -/
theorem foldedBias_eq_div (fold : T → Q) (w σ : T → ℝ) (corr : Q → ℝ) :
    (∑ q, foldedWeight fold w σ q * foldedSign fold w σ q * corr q) =
      (∑ t, w t * σ t * corr (fold t)) / totalAbs fold w σ := by
  simp only [foldedWeight_mul_sign, div_mul_eq_mul_div, ← sum_div, signedMass_pairing]

/-- The total absolute mass never exceeds the original probability mass. -/
theorem totalAbs_le_weight_sum (fold : T → Q) (w σ : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hσ : ∀ t, |σ t| ≤ 1) :
    totalAbs fold w σ ≤ ∑ t, w t := by
  unfold totalAbs signedMass
  calc
    _ ≤ ∑ q, ∑ t, |if fold t = q then w t * σ t else 0| :=
      sum_le_sum fun q _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ q, ∑ t, if fold t = q then w t else 0 := by
      refine sum_le_sum fun q _ => sum_le_sum fun t _ => ?_
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hw t)]
        exact mul_le_of_le_one_right (hw t) (hσ t)
      · simp
    _ = _ := by rw [sum_comm]; simp

/-- A bounded correlator with raw bias r certifies at least r surviving mass.
It can be chosen edge-by-edge because the folded question triple identifies the edge. -/
theorem rawBias_le_totalAbs (fold : T → Q) (w σ : T → ℝ) (corr : Q → ℝ)
    (hc : ∀ q, |corr q| ≤ 1) :
    (∑ t, w t * σ t * corr (fold t)) ≤ totalAbs fold w σ := by
  rw [← signedMass_pairing]
  exact sum_le_sum fun q _ =>
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc q))

#print axioms foldedBias_eq_div
#print axioms totalAbs_le_weight_sum
#print axioms rawBias_le_totalAbs

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORNormalize
