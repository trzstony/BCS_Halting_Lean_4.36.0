module

public import Papers.LowTotalDegree.BCSHalting.ALTRankNormalizedComparison
public import Papers.LowTotalDegree.BCSHalting.ALTAssemblyRateLimit
import Mathlib.Tactic

/-! The quantitative final finite comparison and its uniform zero-error limit. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTAssemblyUniformRate

open Matrix Round
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d J : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype J]
local notation "M" => Matrix d d ℂ

/-- Bounds on the retained rectangles and their two trace losses give the comparison
uniformly on every ambient contraction. -/
theorem finite_compare (P : J → M) (hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i j, i ≠ j → P i * P j = 0)
    (Q : M) (hQ : IsProj Q) (hSum : IsProj (∑ i, P i))
    (F G : M →ₗ[ℂ] M) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hF : ∀ X, ‖F X‖ ≤ ‖X‖)
    (hG : ∀ X, G ((∑ i, P i) * X * (∑ i, P i)) = G X)
    (hLocal : ∀ i j, ∀ Y : M, P i * Y = Y → Y * P j = Y →
      P i * (F Y - G Y) = F Y - G Y ∧ (F Y - G Y) * P j = F Y - G Y ∧
        ‖F Y - G Y‖ ≤ (113 * Real.sqrt ρ) * ‖Y‖)
    (hLoss : (1 - ∑ i, P i).trace.re / Fintype.card d ≤ 64 * ρ ^ 2)
    (hTrim : ((∑ i, P i) - Q).trace.re ≤ (3 * ρ) * (∑ i, P i).trace.re)
    (X : M) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef) :
    ‖F X - (G X + (1 - Q) * X * (1 - Q))‖ / Real.sqrt (Fintype.card d) ≤ rate ρ := by
  have he : 0 ≤ 113 * Real.sqrt ρ := by positivity
  have hb := ALTLocalToAmbientComparison.compare P hP hOrth Q hQ hSum
    F G (113 * Real.sqrt ρ) he hF hG hLocal X hl hr
  have hn := ALTRankNormalizedComparison.normalized (∑ i, P i) Q _ hSum hQ
    (64 * ρ ^ 2) (3 * ρ) (113 * Real.sqrt ρ) (by positivity) (by positivity) he hLoss hTrim hb
  have hmul : (2 : ℝ) * (64 * ρ ^ 2) = 128 * ρ ^ 2 := by ring
  simpa only [rate, hmul] using hn

end Papers.LowTotalDegree.BCSHalting.ALTAssemblyUniformRate
