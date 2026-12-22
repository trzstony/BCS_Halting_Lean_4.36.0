module

public import Papers.LowTotalDegree.BCSHalting.ALTRectangleAssemblyNorm
public import Papers.LowTotalDegree.BCSHalting.ALTReconstructTrim
import Mathlib.Tactic

/-! Ambient reconstruction follows from uniform block estimates and the trace loss. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTLocalToAmbientComparison

open Matrix Round ALTRectangleAssemblyNorm ALTReconstructTrim
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
local notation "M" => Matrix d d ℂ

theorem compare (P : J → M) (hP : ∀ i, IsProj (P i))
    (hOrth : ∀ i j, i ≠ j → P i * P j = 0)
    (Q : M) (hQ : IsProj Q) (hSum : IsProj (∑ i, P i))
    (F G : M →ₗ[ℂ] M) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ X, ‖F X‖ ≤ ‖X‖)
    (hG : ∀ X, G ((∑ i, P i) * X * (∑ i, P i)) = G X)
    (hLocal : ∀ i j, ∀ Y : M, P i * Y = Y → Y * P j = Y →
      P i * (F Y - G Y) = F Y - G Y ∧ (F Y - G Y) * P j = F Y - G Y ∧
        ‖F Y - G Y‖ ≤ ε * ‖Y‖)
    (X : M) (hl : (1 - Xᴴ * X).PosSemidef) (hr : (1 - X * Xᴴ).PosSemidef) :
    ‖F X - (G X + (1 - Q) * X * (1 - Q))‖ ≤
      Real.sqrt (2 * (1 - ∑ i, P i).trace.re) + ε * Real.sqrt (∑ i, P i).trace.re +
        Real.sqrt (1 - Q).trace.re := by
  apply compare_on_original F G (∑ i, P i) Q hSum hQ ε hε hF hG _ X hl hr
  intro A hAl hAr
  have he : (∑ i, P i) * A * (∑ j, P j) = A := by rw [hAl, hAr]
  have h := compare_compression P (fun i => (hP i).1) (fun i => (hP i).2)
    hOrth F G A ε hε hLocal
  rwa [he] at h

end Papers.LowTotalDegree.BCSHalting.ALTLocalToAmbientComparison
