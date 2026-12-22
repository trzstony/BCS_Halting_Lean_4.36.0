module

public import Papers.LowTotalDegree.BCSHalting.ALTGoodCorner
public import Papers.LowTotalDegree.BCSHalting.UniformSmoothingSlack
import Mathlib.Tactic

/-! Upgrade the two matrix error limits on all contraction selections
to one uniform scalar slack, the exact input to the good-corner lemma. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTUniformSmoothing

open Filter Set ALTMaximalBadFamily ALTSignedMatrixFamily ALTEnergyVectors ALTBadCornerBudgets
open ALTNormalizedCoarea
open scoped Topology ComplexOrder

variable {k : Type} [Fintype k]

def controlError {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n) (κ : ℝ) (X : M n) : ℝ :=
  max (‖residualVec Φ X‖ - ‖gapEnergyVec U κ X‖) ‖energyVec U (Φ X)‖

theorem controlError_nonneg {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n) (κ : ℝ) (X : M n) :
    0 ≤ controlError U Φ κ X := (norm_nonneg _).trans (le_max_right _ _)

theorem uniform_of_error {n : Type} [Fintype n] [DecidableEq n]
    (U : k → unitary (M n)) (Φ : M n →ₗ[ℂ] M n) (κ β : ℝ)
    (h : ∀ X, Contraction X → controlError U Φ κ X ≤ β) :
    UniformControls U Φ κ β := by
  constructor
  · intro X hX
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (h X hX))
  · intro X hX
    have hnorm : ‖energyVec U (Φ X)‖ ≤ β := (le_max_right _ _).trans (h X hX)
    exact (energyVec_norm_sq U (Φ X)) ▸ pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem exists_uniform_controls (dim : ℕ → ℕ) (l : Filter ℕ)
    (U : (i : ℕ) → k → unitary (M (Fin (dim i))))
    (Φ : (i : ℕ) → M (Fin (dim i)) →ₗ[ℂ] M (Fin (dim i))) (κ : ℝ)
    (hBound : ∀ i, BddAbove (range (fun X : {X : M (Fin (dim i)) // Contraction X} =>
      controlError (U i) (Φ i) κ X.1)))
    (hSelection : ∀ X : (i : ℕ) → {X : M (Fin (dim i)) // Contraction X},
      Tendsto (fun i => controlError (U i) (Φ i) κ (X i).1) l (𝓝 0)) :
    ∃ β : ℕ → ℝ, Tendsto β l (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      ∀ i, UniformControls (U i) (Φ i) κ (β i) := by
  let (i : ℕ) : Nonempty {X : M (Fin (dim i)) // Contraction X} :=
    ⟨⟨0, by simpa [Contraction] using Matrix.PosSemidef.one⟩⟩
  obtain ⟨β, hβ, hβ₀, hGood⟩ := UniformSmoothingSlack.exists_uniform l
    (fun i => {X : M (Fin (dim i)) // Contraction X})
    (fun i X => controlError (U i) (Φ i) κ X.1)
    (fun i X => controlError_nonneg (U i) (Φ i) κ X.1) hBound hSelection
  exact ⟨β, hβ, hβ₀, fun i => uniform_of_error _ _ _ _ (fun X hx => hGood i ⟨X, hx⟩)⟩

end Papers.LowTotalDegree.BCSHalting.ALTUniformSmoothing
