import CornerDetectingComparison

open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.DetectingSupport

open Matrix
open Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
open Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary

noncomputable section

variable {n : Type} {V Ω : Type*} [Fintype n] [DecidableEq n]
  [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [Fintype Ω] [Nonempty Ω]

/-- Restrict a mean test of relator words to each coefficient in the
relator subspace, keeping the original corner and its finite trace. -/
theorem relator_uniformity {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (X : V → U n)
    (hm : ∀ x a, X (x+a) = X x * X a) (a : V) :
    atCorner e ((X a : Matrix n n ℂ) - 1) ‖e‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, atCorner e ((X (s z) : Matrix n n ℂ) - 1) ‖e‖ ^ 2) := by
  have h := corner_uniformity basis s p hp hdet e he X (fun _ => 1) 0 0
    (by intro z; simp [boundary]) (by intro x y; simp [hm, atCorner])
    (by intro x y; simp [atCorner]) a
  simpa only [OneMemClass.coe_one, mul_zero, add_zero] using h

/-- A fixed permutation conjugator preserves exact additivity; this
comparison therefore only needs the boundary estimate on the target map. -/
theorem relabel_uniformity {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (C : U n)
    (X Y : V → U n) (α : ℝ)
    (hX : ∀ x a, X (x+a) = X x * X a)
    (hY : ∀ x a, Y (x+a) = Y x * Y a)
    (hB : ∀ a, boundary e ‖e‖ (Y a) ≤ α) (a : V) :
    atCorner e (((C * X a * C⁻¹ : U n) : Matrix n n ℂ) - Y a) ‖e‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, atCorner e (((C * X (s z) * C⁻¹ : U n) : Matrix n n ℂ) -
        Y (s z)) ‖e‖ ^ 2) + (1 + p⁻¹) * (40 * α) := by
  have hc (x y : V) : C * X (x+y) * C⁻¹ =
      (C * X x * C⁻¹) * (C * X y * C⁻¹) := by rw [hX]; group
  have h := corner_uniformity basis s p hp hdet e he (fun z => C * X z * C⁻¹) Y α 0
    hB (by intro x y; simp [hc, atCorner]) (by intro x y; simp [hY, atCorner]) a
  convert h using 1; ring

end

end HaltingLCS.DetectingSupport
