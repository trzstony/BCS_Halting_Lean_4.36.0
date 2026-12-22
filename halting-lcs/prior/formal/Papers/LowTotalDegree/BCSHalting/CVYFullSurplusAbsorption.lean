module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Absorb the weighted spectral leakage by the exact surplus trace and
convert the representation score to the CVY coefficient-one recurrence. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullSurplusAbsorption

theorem root_absorb (W E C : ℝ) (hW : 0 ≤ W) (hE : 0 ≤ E) :
    C * √(W * E) ≤ W / 2 + (C ^ 2 / 2) * E := by
  rw [Real.sqrt_mul hW]
  have h := sq_nonneg (√W - C * √E)
  rw [sub_sq, Real.sq_sqrt hW, mul_pow, Real.sq_sqrt hE] at h
  nlinarith only [h]

/-- With the trace reserve, the manuscript's score lower bound yields its
exact recurrence, not a weakened final coefficient. `Cv` bounds the
walk variance and `C` bounds the two reconstructed block score losses. -/
theorem recurrence_of_score (F h v W u E Δ γ Cv C B : ℝ)
    (_hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 2) (hW : 0 ≤ W) (hE : 0 ≤ E) (hΔ : E ≤ Δ)
    (hv : v ≤ Cv * E) (hB : 2 ≤ B)
    (hBsum : (1 - γ) * Cv + C + C ^ 2 / 2 ≤ B)
    (hF : (1 - γ) * (h - v + W) + γ * (1 - u) - C * (E + √(W * E)) ≤ F) :
    1 - F ≤ (1 - γ) * (1 - h) + γ * u + B * Δ := by
  have hAbs := root_absorb W E C hW hE
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 - γ by linarith)
  have hW' := mul_nonneg (show 0 ≤ (1 - γ) - 1 / 2 by linarith) hW
  have hE' : ((1 - γ) * Cv + C + C ^ 2 / 2) * E ≤ B * Δ :=
    (mul_le_mul_of_nonneg_right hBsum hE).trans
      (mul_le_mul_of_nonneg_left hΔ (by linarith))
  nlinarith only [hAbs, hv', hW', hE', hF]

end Papers.LowTotalDegree.BCSHalting.CVYFullSurplusAbsorption
