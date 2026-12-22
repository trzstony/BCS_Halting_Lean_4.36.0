module

public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralClipScalar
public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralThreshold
import Mathlib.Tactic

/-! Spectral leakage is controlled by a row-weighted quadratic energy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSpectralWeightedLeakage

open Finset CVYFullSpectralClipScalar CVYFullSpectralThreshold

variable {I : Type} [Fintype I] [DecidableEq I]

def energy (w : I × I → ℝ) (a : I → ℝ) : ℝ :=
  ∑ ij, w ij * (a ij.1 - a ij.2) ^ 2

def totalSurplus (a : I → ℝ) : ℝ := ∑ i, surplus (a i)

def leakage (w : I × I → ℝ) (S : Sample I) : ℝ :=
  ∑ ij, w ij * ((1 - cutBit S ij.1) * cutBit S ij.2)

theorem average_eq (q : I → ℝ) (L : ThresholdLaw q) (w : I × I → ℝ) :
    (∑ S, L.mass S * leakage w S) = ∑ ij, w ij * max (q ij.2 - q ij.1) 0 := by
  simp only [leakage, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [← L.cross ij.1 ij.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

omit [DecidableEq I] in
theorem variation_le (w : I × I → ℝ) (hw : ∀ ij, 0 ≤ w ij)
    (hrow : ∀ i, ∑ j, w (i, j) = 1) (a : I → ℝ)
    (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ 1) :
    (∑ ij, w ij * |clip (a ij.1) - clip (a ij.2)|) ≤
      4 * √(totalSurplus a) * √(energy w a) + 4 * energy w a := by
  let X (ij : I × I) := √(w ij) * (a ij.1 * √(1 - a ij.1 ^ 2))
  let Y (ij : I × I) := √(w ij) * |a ij.1 - a ij.2|
  have hx (ij : I × I) : X ij ^ 2 = w ij * surplus (a ij.1) := by
    dsimp only [X, surplus]
    rw [mul_pow, Real.sq_sqrt (hw ij), mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr (square_le_one (h₀ ij.1) (h₁ ij.1)))]
  have hy (ij : I × I) : Y ij ^ 2 = w ij * (a ij.1 - a ij.2) ^ 2 := by
    dsimp only [Y]
    rw [mul_pow, Real.sq_sqrt (hw ij), sq_abs]
  have hxy (ij : I × I) : X ij * Y ij =
      w ij * (a ij.1 * √(1 - a ij.1 ^ 2)) * |a ij.1 - a ij.2| := by
    dsimp only [X, Y]
    calc
      _ = (√(w ij) * √(w ij)) * (a ij.1 * √(1 - a ij.1 ^ 2)) * |a ij.1 - a ij.2| := by
        ring
      _ = _ := by rw [Real.mul_self_sqrt (hw ij)]
  have hX : (∑ ij, X ij ^ 2) = totalSurplus a := by
    simp only [hx, Fintype.sum_prod_type, totalSurplus]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, hrow, one_mul]
  have hY : (∑ ij, Y ij ^ 2) = energy w a := by
    simp only [hy, energy]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I)) X Y
  rw [hX, hY] at hCS
  calc
    (∑ ij, w ij * |clip (a ij.1) - clip (a ij.2)|) ≤
        ∑ ij, w ij * (4 * a ij.1 * √(1 - a ij.1 ^ 2) * |a ij.1 - a ij.2| +
          4 * (a ij.1 - a ij.2) ^ 2) := by
      apply Finset.sum_le_sum
      intro ij _
      apply mul_le_mul_of_nonneg_left _ (hw ij)
      rw [← sq_abs (a ij.1 - a ij.2)]
      exact clip_difference (h₀ ij.1) (h₁ ij.1) (h₀ ij.2) (h₁ ij.2)
    _ = 4 * (∑ ij, X ij * Y ij) + 4 * energy w a := by
      simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [hxy]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hCS (by norm_num : 0 ≤ (4 : ℝ))) le_rfl

/-- With unit row weights, the exact CVY coefficient-four leakage bound
holds for one shared finite cut, averaged over the threshold law. -/
theorem average_leakage_le (w : I × I → ℝ) (hw : ∀ ij, 0 ≤ w ij)
    (hrow : ∀ i, ∑ j, w (i, j) = 1) (a : I → ℝ)
    (h₀ : ∀ i, 0 ≤ a i) (h₁ : ∀ i, a i ≤ 1) (L : ThresholdLaw (fun i => clip (a i))) :
    (∑ S, L.mass S * leakage w S) ≤
      4 * √(totalSurplus a) * √(energy w a) + 4 * energy w a := by
  rw [average_eq]
  refine le_trans ?_ (variation_le w hw hrow a h₀ h₁)
  apply Finset.sum_le_sum
  intro ij _
  apply mul_le_mul_of_nonneg_left _ (hw ij)
  exact max_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)) (abs_nonneg _)

end Papers.LowTotalDegree.BCSHalting.CVYFullSpectralWeightedLeakage
