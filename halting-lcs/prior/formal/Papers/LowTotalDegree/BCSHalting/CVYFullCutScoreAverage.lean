module

public import Papers.LowTotalDegree.BCSHalting.CVYFullSpectralAveraging
public import Papers.LowTotalDegree.BCSHalting.CVYFullSurplusAbsorption
import Mathlib.Tactic

/-! Average the exact retained and complementary score with the shared
finite threshold. The constants here depend only on the fixed relator
length, bounded-length stability factor, and chosen expander gap. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullCutScoreAverage

open Finset

variable {I : Type} [Fintype I]

def leakageCoefficient (C₁ L : ℝ) : ℝ := 5 + 8 * C₁ * L ^ 2

def absorbCoefficient (C₁ L C₀ : ℝ) : ℝ :=
  4 * C₁ * C₀ + leakageCoefficient C₁ L * (4 * C₀ + 4 * √C₀)

def recurrenceCoefficient (C₁ L g : ℝ) : ℝ :=
  let C := absorbCoefficient C₁ L (128 + 256 / g)
  2 + 4 / g + C + C ^ 2 / 2

theorem leakage_at_total_energy (W Eg E C₀ : ℝ) (hW : 0 ≤ W) (_hE : 0 ≤ E)
    (hEg : Eg ≤ C₀ * E) (hC : 0 ≤ C₀) :
    4 * √W * √Eg + 4 * Eg ≤ 4 * √C₀ * √(W * E) + 4 * C₀ * E := by
  calc
    _ ≤ 4 * √W * √(C₀ * E) + 4 * (C₀ * E) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEg) (by positivity))
        (mul_le_mul_of_nonneg_left hEg (by norm_num))
    _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_mul hW]; ring

set_option maxHeartbeats 700000 in
-- Sum the signed score budget first, then apply both nonnegative weighted defect bounds.
theorem cut_score_average (w T ell z : I → ℝ) (F h v W u E γ L C₀ C₁ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hell : ∀ i, 0 ≤ ell i)
    (hγ : γ ≤ 1 / 2) (hE : 0 ≤ E) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT : (∑ i, w i * T i) = h - v + W)
    (hl : (∑ i, w i * ell i) ≤ 4 * √C₀ * √(W * E) + 4 * C₀ * E)
    (hz : (∑ i, w i * z i) ≤ 2 * C₀ * E)
    (hF : ∀ i, (1 - γ) * T i + γ * (1 - u) -
      ((4 + 2 * γ + 8 * C₁ * L ^ 2) * ell i + 2 * C₁ * z i) ≤ F) :
    (1 - γ) * (h - v + W) + γ * (1 - u) -
      absorbCoefficient C₁ L C₀ * (E + √(W * E)) ≤ F := by
  let k := leakageCoefficient C₁ L
  have hk : 0 ≤ k := by dsimp [k, leakageCoefficient]; positivity
  have hK : 4 + 2 * γ + 8 * C₁ * L ^ 2 ≤ k := by dsimp [k, leakageCoefficient]; linarith
  have hLocal (i : I) : (1 - γ) * T i + γ * (1 - u) - (k * ell i + 2 * C₁ * z i) ≤ F := by
    have hh := mul_le_mul_of_nonneg_right hK (hell i)
    linarith only [hh, hF i]
  have hSum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (hLocal i) (hw i)
  have hExpand : (∑ i, w i * ((1 - γ) * T i + γ * (1 - u) - (k * ell i + 2 * C₁ * z i))) =
      (1 - γ) * (∑ i, w i * T i) + γ * (1 - u) * (∑ i, w i) -
        (k * (∑ i, w i * ell i) + 2 * C₁ * (∑ i, w i * z i)) := by
    let c := γ * (1 - u)
    change (∑ i, w i * ((1 - γ) * T i + c - (k * ell i + 2 * C₁ * z i))) =
      (1 - γ) * (∑ i, w i * T i) + c * (∑ i, w i) -
        (k * (∑ i, w i * ell i) + 2 * C₁ * (∑ i, w i * z i))
    have hLin (a : ℝ) (f : I → ℝ) : (∑ i, w i * (a * f i)) = a * ∑ i, w i * f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hConst : (∑ i, w i * c) = c * ∑ i, w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [show (∑ i, w i * ((1 - γ) * T i + c - (k * ell i + 2 * C₁ * z i))) =
          (∑ i, w i * ((1 - γ) * T i)) + (∑ i, w i * c) -
            ((∑ i, w i * (k * ell i)) + (∑ i, w i * ((2 * C₁) * z i))) by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]]
    rw [hLin, hConst, hLin, hLin]
  rw [hExpand, hT, hw₁, mul_one, ← Finset.sum_mul, hw₁, one_mul] at hSum
  have hl' := mul_le_mul_of_nonneg_left hl hk
  have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * C₁ by positivity)
  have hCost : k * (4 * √C₀ * √(W * E) + 4 * C₀ * E) + 2 * C₁ * (2 * C₀ * E) ≤
      (4 * C₁ * C₀ + k * (4 * C₀ + 4 * √C₀)) * (E + √(W * E)) := by
    have hDifference :
        (4 * C₁ * C₀ + k * (4 * C₀ + 4 * √C₀)) * (E + √(W * E)) -
          (k * (4 * √C₀ * √(W * E) + 4 * C₀ * E) + 2 * C₁ * (2 * C₀ * E)) =
        k * (4 * √C₀) * E + (4 * C₁ * C₀ + k * (4 * C₀)) * √(W * E) := by ring
    exact sub_nonneg.mp (hDifference.symm ▸ (by positivity :
      0 ≤ k * (4 * √C₀) * E + (4 * C₁ * C₀ + k * (4 * C₀)) * √(W * E)))
  -- The relator bound has an additional factor two from `f(A) ≤ 2 A²`.
  have hCeq : 4 * C₁ * C₀ + k * (4 * C₀ + 4 * √C₀) = absorbCoefficient C₁ L C₀ := by
    rfl
  rw [← hCeq]
  linarith only [hSum, hl', hz', hCost]

end Papers.LowTotalDegree.BCSHalting.CVYFullCutScoreAverage
