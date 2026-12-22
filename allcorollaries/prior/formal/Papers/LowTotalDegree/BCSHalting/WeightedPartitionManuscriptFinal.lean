module

public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionSpectralInterface
public import Papers.LowTotalDegree.BCSHalting.WeightedSelectedScalars
import Mathlib.Tactic

/-! The expanding-partition theorem for arbitrary positive finite
probability weights, with the manuscript's bounded-class spectral gap. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset ContinuousLinearMap
open WeightedPartitionFixed WeightedPartitionVarianceSum WeightedAlmostErgodic
open WeightedCutBoundary WeightedCutGlobal WeightedCutIteration
open scoped BigOperators Topology InnerProductSpace

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The bounded tracial-algebra and conditional-walk conclusions, with
the optional exceptional block encoded by the label `none`. -/
structure ExpandingPartitionConclusion
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hPos : ∀ i x, 0 < μ i x) (ω : Ultrafilter ℕ) (κ : ℝ) where
  blocks : ∀ i, List (Finset (X i))
  label : ∀ i, X i → Option (Fin (blocks i).length)
  exceptional_null : Tendsto (fun i => cutMass (μ i) (bits (label i) none)) ω (𝓝 0)
  expands : ∀ i j, j ≠ none →
    Expands (μ i) (fun A => boundary (w i) (cutBits A)) (κ / 64) (fiber (label i) j)
  boundary_null : Tendsto (boundarySum w label) ω (𝓝 0)
  fixed_algebra : invariantAlgebra μ w hW ω = blockAlgebra μ hW.mass_nonneg ω label
  relative_mean_null : Tendsto (fun i => ∑ j, cutMass (μ i) (bits (label i) j) *
    (boundary (w i) (bits (label i) j) / cutMass (μ i) (bits (label i) j))) ω (𝓝 0)
  held_scalar : ∀ j : ∀ i, Fin (blocks i).length,
    let B := fun i => bits (label i) (some (j i))
    ∀ hB : ∀ i, 0 < cutMass (μ i) (B i),
      Tendsto (fun i => boundary (w i) (B i) / cutMass (μ i) (B i)) ω (𝓝 0) →
      let ν := selectedMass μ B
      let W := selectedWeight μ w B
      let hV := selectedReversible μ w hW B hB
      let T := quotientWalk ν W hV (selectedMass_pos μ B hPos hB) ω
      ∀ a, T a = a → ∃ z : ℂ, a = mkClass ν hV.mass_nonneg ω (scalarSeq z)

/-- The exact finite partition, bounded fixed-algebra identification, and
scalarity of the actual normalized kept-block walk. No ambient weak-operator
realization is needed for these tracial-quotient assertions. -/
theorem weighted_expanding_partition
    (μ : ∀ i, X i → ℝ) (w : ∀ i, X i → X i → ℝ) (hW : Reversible μ w)
    (hPos : ∀ i x, 0 < μ i x) (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)
    (hω : Tendsto id (ω : Filter ℕ) atTop)
    (hLazy : ∀ i x, μ i x / 2 ≤ w i x x) (κ : ℝ) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hGap : ∀ f : BoundedSeq X,
      let x := completeClass μ hW.mass_nonneg hSum ω f
      κ * ‖x - invariantProjection μ w hW hSum ω x‖ ^ 2 ≤
        (1 - completedWalk μ w hW hPos hSum ω).reApplyInnerSelf x) :
    Nonempty (ExpandingPartitionConclusion μ w hW hPos ω κ) := by
  obtain ⟨blocks, l, hEx, hExp, hBd, hEq, hRel⟩ :=
    partition_of_invariant_gap μ w hW hPos hSum ω hω hLazy κ hκ hκ₁ hGap
  refine ⟨⟨blocks, l, hEx, hExp, hBd, hEq, hRel, ?_⟩⟩
  intro j
  dsimp only
  let B := fun i => bits (l i) (some (j i))
  intro hB hOut
  have he := selected_held_fixed_scalar μ w hW hPos B hB ω (κ / 64) (by positivity)
    (fun i => expand_bits (μ i) (w i) (l i) (some (j i)) (κ / 64)
      (hExp i _ (by simp))) hOut
  exact he

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
