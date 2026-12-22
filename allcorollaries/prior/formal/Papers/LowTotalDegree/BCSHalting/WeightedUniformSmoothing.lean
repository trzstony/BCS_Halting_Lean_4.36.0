module

public import Papers.LowTotalDegree.BCSHalting.WeightedSmoothingPartition
public import Papers.LowTotalDegree.BCSHalting.UniformSmoothingSlack
import Mathlib.Tactic

/-! Uniformization of generic weighted smoothing without a choice
of maxima or a fixed finite cardinality. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedUniformSmoothing

open Filter Set WeightedCutHilbert WeightedCoareaEnergy
open scoped Topology

variable {X : ℕ → Type} [∀ i, Fintype (X i)]

abbrev Test (i : ℕ) := {f : X i → ℝ // ∀ x, |f x| ≤ 1}

instance (i : ℕ) : Nonempty (Test (X := X) i) :=
  ⟨⟨0, fun _ => by simp⟩⟩

def slack (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (smooth : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ)) (κ : ℝ)
    (i : ℕ) (f : Test (X := X) i) : ℝ :=
  max (‖measureVector (μ i) (f.1 - smooth i f.1)‖ -
       ‖(Real.sqrt κ)⁻¹ • energyVector (w i) f.1‖)
      ‖energyVector (w i) (smooth i f.1)‖

theorem slack_nonneg (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (smooth : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ)) (κ : ℝ)
    (i : ℕ) (f : Test (X := X) i) : 0 ≤ slack w μ smooth κ i f :=
  (norm_nonneg _).trans (le_max_right _ _)

theorem exists_uniform_controls (l : Filter ℕ)
    (w : ∀ i, X i → X i → ℝ) (μ : ∀ i, X i → ℝ)
    (smooth : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ)) (κ : ℝ)
    (hBound : ∀ i, BddAbove (range (slack w μ smooth κ i)))
    (hSelection : ∀ f : ∀ i, Test (X := X) i,
      Tendsto (fun i => slack w μ smooth κ i (f i)) l (𝓝 0)) :
    ∃ β : ℕ → ℝ, Tendsto β l (𝓝 0) ∧ (∀ i, 0 ≤ β i) ∧
      (∀ i (f : Test (X := X) i),
        ‖measureVector (μ i) (f.1 - smooth i f.1)‖ ≤
          ‖(Real.sqrt κ)⁻¹ • energyVector (w i) f.1‖ + β i) ∧
      (∀ i (f : Test (X := X) i), ‖energyVector (w i) (smooth i f.1)‖ ^ 2 ≤ β i ^ 2) := by
  obtain ⟨β, hβ, h₀, hGood⟩ := UniformSmoothingSlack.exists_uniform l
    (Test (X := X)) (slack w μ smooth κ) (slack_nonneg w μ smooth κ) hBound hSelection
  refine ⟨β, hβ, h₀, ?_, ?_⟩
  · intro i f
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (hGood i f))
  · intro i f
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (hGood i f)) 2

end Papers.LowTotalDegree.BCSHalting.WeightedUniformSmoothing
