module

public import Papers.LowTotalDegree.BCSHalting.TracialBoundedProductLimit
public import Papers.LowTotalDegree.BCSHalting.CenterConditionalGood
import Mathlib.Tactic

/-! The actual positive spectral approximants and their complements
are internal center coefficient contractions. This allows the finite
good-mask inequalities to pass to tracial limits through products. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialSpectralGoodCoefficients

open Filter CenterSignRounding CenterCoefficientBall CenterSoftSign TracialMatrixQuotient
open TracialBoundedClosure TracialHilbertAction TracialDenseBounds
open TracialCenterSpectralCovariance TracialCenterSoftLimit TracialPositiveSpectralLimit
open scoped BigOperators Matrix.Norms.Frobenius

variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (Z : ∀ i, Atoms (J i) (Fin (dim i)))

def positiveCoeff (k x : ℝ) : ℝ := (1 + soft k x) / 2

theorem positiveCoeff_range (k x : ℝ) : 0 ≤ positiveCoeff k x ∧ positiveCoeff k x ≤ 1 := by
  obtain ⟨hL, hU⟩ := abs_le.mp (soft_abs k x)
  unfold positiveCoeff
  constructor <;> linarith

theorem positive_seq_form (f : ∀ i, J i → ℝ) (n i : ℕ) :
    (positiveSeq dim Z f n).val i = form (Z i) (fun j => positiveCoeff ((n : ℝ) + 1) (f i j)) := by
  change (1 / 2 : ℂ) • (1 + form (Z i) (fun j => soft ((n : ℝ) + 1) (f i j))) = _
  have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hHalf, ← form_one (Z i), ← form_add, ← form_smul]
  congr 1
  funext j
  unfold positiveCoeff
  ring

theorem complement_seq_form (f : ∀ i, J i → ℝ) (n i : ℕ) :
    (1 - positiveSeq dim Z f n).val i =
      form (Z i) (fun j => 1 - positiveCoeff ((n : ℝ) + 1) (f i j)) := by
  change 1 - (positiveSeq dim Z f n).val i = _
  rw [positive_seq_form, ← form_one (Z i), form_sub]

theorem complement_seq_bound (f : ∀ i, J i → ℝ) (n : ℕ) :
    BoundBy dim 1 (1 - positiveSeq dim Z f n) := by
  intro i X
  rw [complement_seq_form, one_mul]
  have hf (j : J i) : |1 - positiveCoeff ((n : ℝ) + 1) (f i j)| ≤ 1 := by
    obtain ⟨hL, hU⟩ := positiveCoeff_range ((n : ℝ) + 1) (f i j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨form_left_contraction (Z i) _ hf X, form_right_contraction (Z i) _ hf X⟩

theorem dense_sub (X Y : BSeq dim) :
    dense dim Ω (X - Y) = dense dim Ω X - dense dim Ω Y :=
  (denseLinear dim Ω).map_sub X Y

end Papers.LowTotalDegree.BCSHalting.TracialSpectralGoodCoefficients
