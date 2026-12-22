module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionThreshold
import Mathlib.Tactic

/-! The (normalized) squared Hilbert--Schmidt distance between projections
controls the absolute difference of their (normalized) ranks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace

open Matrix ALTProjectionThreshold ALTNormalizedCoarea
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem trace_overlap_le_left (P F : Matrix n n ℂ)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (hF : Fᴴ = F) (hF₂ : F * F = F) :
    (Matrix.trace (P * F)).re ≤ (Matrix.trace P).re := by
  classical
  obtain ⟨hF', hF'₂⟩ := complement_projection F hF hF₂
  have hpos := (projection_pos (1 - F) hF' hF'₂).conjTranspose_mul_mul_same P
  have h := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  rw [hP, Matrix.trace_mul_cycle, hP₂, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem projection_dist_sq_trace (P F : Matrix n n ℂ)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (hF : Fᴴ = F) (hF₂ : F * F = F) :
    ‖F - P‖ ^ 2 = (Matrix.trace F).re + (Matrix.trace P).re - 2 * (Matrix.trace (P * F)).re := by
  rw [frobenius_sq_trace, Matrix.conjTranspose_sub, hF, hP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, hP₂, hF₂, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.trace_mul_comm F P]
  ring

theorem trace_diff_le (P F : Matrix n n ℂ)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (hF : Fᴴ = F) (hF₂ : F * F = F) :
    |(Matrix.trace F).re - (Matrix.trace P).re| ≤ ‖F - P‖ ^ 2 := by
  have ha := trace_overlap_le_left P F hP hP₂ hF hF₂
  have hb := trace_overlap_le_left F P hF hF₂ hP hP₂
  rw [Matrix.trace_mul_comm F P] at hb
  rw [projection_dist_sq_trace P F hP hP₂ hF hF₂, abs_le]
  constructor <;> linarith

def normalizedDistSq (P F : Matrix n n ℂ) : ℝ := ‖F - P‖ ^ 2 / Fintype.card n

theorem normalized_trace_diff_le [Nonempty n] (P F : Matrix n n ℂ)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (hF : Fᴴ = F) (hF₂ : F * F = F) :
    |normalizedTrace F - normalizedTrace P| ≤ normalizedDistSq P F := by
  unfold normalizedTrace normalizedDistSq
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card n : ℝ))]
  exact div_le_div_of_nonneg_right (trace_diff_le P F hP hP₂ hF hF₂) (by positivity)

theorem normalized_threshold_distance [Nonempty n] (X P : Matrix n n ℂ) (hX : X.IsHermitian)
    (hP : Pᴴ = P) (hP₂ : P * P = P) (s : ℝ) (hs₀ : 1 / 3 ≤ s) (hs₁ : s ≤ 2 / 3) :
    normalizedDistSq P (ALTHermitianCoarea.spectralCut hX s) ≤ 9 * normalizedDistSq P X := by
  unfold normalizedDistSq
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (spectral_threshold_distance X P hX hP hP₂ s hs₀ hs₁)
    (by positivity)

end Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
