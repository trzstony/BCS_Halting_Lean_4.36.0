import NativeQuadraticAnalyticSelectedActualSelectedBlockCenter
import NativeQuadraticAnalyticSelectedActualSelectedCoordinateMask
import NativeQuadraticAnalyticSelectedActualMeanSelectedControls

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Aggregate the actual averaged controls on the already supplied live
projection partition. The extra penalty is local slack plus the mean
of the original generator leakage, on that same projection. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualSelectedBlock

open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open CenterRankExpectation CenterRankClassAlgebra CenterMaskedRankModel
open CornerWordTransport BlockDiagonalGap UniformWordProjections
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder Classical

noncomputable section

variable {J Y S : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [∀ i, Fintype (Y i)] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
variable (dim : ℕ → ℕ) [∀ i, Nonempty (Fin (dim i))]
variable (n r : ∀ i, J i → ℕ) [∀ i j, NeZero (r i j)]
variable (T : ∀ i, Model (n i) (r i) ≃⋆ₐ[ℂ] Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
variable (U : ∀ i, S i → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
variable (Ω : Ultrafilter ℕ)
local notation "M₀" i => Matrix (Fin (dim i)) (Fin (dim i)) ℂ

set_option maxHeartbeats 1500000 in
theorem actual_live_mean_controls (Q : ∀ i, Y i → M₀ i)
    (hp : ∀ i, Partition (Q i)) (hne : ∀ i y, Q i y ≠ 0)
    (hm : ∀ i y, Q i y ∈ rankAlgebra (n i) (r i) (T i))
    (C : ℝ) (hC : 0 ≤ C) (β₁ β₂ : ℕ → ℝ)
    (hβ₁ : Tendsto β₁ Ω (𝓝 0)) (hβ₂ : Tendsto β₂ Ω (𝓝 0)) (hβ₂₀ : ∀ i, 0 ≤ β₂ i)
    (hNear : ∀ i (X : M₀ i), (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ‖X - ambient (n i) (r i) (T i) X‖ ^ 2 / dim i ≤ C * meanEnergy (U i) X + β₁ i)
    (hRev : ∀ i (X : M₀ i), (1 - Xᴴ * X).PosSemidef → (1 - X * Xᴴ).PosSemidef →
      ambient (n i) (r i) (T i) X = X → meanEnergy (U i) X ≤ β₂ i) :
    ∃ (v : ∀ i, ∀ _s : S i, ∀ y : Y i, CornerUnitary (Q i y)) (ρ : ∀ i, Y i → ℝ),
      (∀ i y, 0 ≤ ρ i y) ∧
      Tendsto (fun i => ∑ y : Y i, mass (Q i y) * (ρ i y + localLeakage (U i) (Q i y)))
        Ω (𝓝 0) ∧
      (∀ i y s, (‖(U i s : M₀ i) * Q i y - (v i s y).val‖ / Real.sqrt (Q i y).trace.re) ^ 2 ≤
          cutEnergy (Q i y) (U i s) (Q i y)) ∧
      (∀ i y (X : LocalContraction (Q i y)),
        ‖X.val - ambient (n i) (r i) (T i) X.val‖ ^ 2 / (Q i y).trace.re ≤
          C * (𝔼 s, cutEnergy (Q i y) (v i s y).val X.val) + ρ i y) ∧
      ∀ i y (X : LocalContraction (Q i y)), ambient (n i) (r i) (T i) X.val = X.val →
        (𝔼 s, cutEnergy (Q i y) (v i s y).val X.val) ≤ ρ i y := by
  have hTr (i : ℕ) (y : Y i) : 0 < (Q i y).trace.re := by
    have ht := partition_mass_pos (hp i) y (hne i y)
    change 0 < (Q i y).trace.re / (Fintype.card (Fin (dim i)) : ℝ) at ht
    exact (div_pos_iff.mp ht).resolve_right (fun h => not_lt_of_ge (by positivity) h.2) |>.1
  have ht (i : ℕ) := actual_finite_selected_controls (n i) (r i) (T i) (hp i) (hm i)
    (U i) C (β₁ i) (β₂ i) hC (hβ₂₀ i)
    (fun X h₁ h₂ => by simpa only [Fintype.card_fin] using hNear i X h₁ h₂)
    (fun X h₁ h₂ h₃ => hRev i X h₁ h₂ h₃)
  choose v ρ hρ hsum hPolar hLoc hR using ht
  refine ⟨v,ρ,hρ,?_,fun i y => hPolar i y (hTr i y),
    fun i y => hLoc i y (hTr i y), fun i y => hR i y (hTr i y)⟩
  have hBound : Tendsto (fun i => β₁ i + 2 * β₂ i + (C + 1) * (8 * Real.sqrt (β₂ i))) Ω (𝓝 0) := by
    have h := (hβ₁.add (hβ₂.const_mul 2)).add ((hβ₂.sqrt.const_mul 8).const_mul (C + 1))
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using h
  apply tendsto_const_nhds.squeeze hBound
  · intro i
    exact sum_nonneg fun y _ => mul_nonneg (partition_mass_pos (hp i) y (hne i y)).le
      (add_nonneg (hρ i y) (localLeakage_nonneg _ _))
  · exact fun i => hsum i

end
end HaltingLCS.QuadraticSelected
