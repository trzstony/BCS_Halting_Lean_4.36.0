import NormalizedCenterWalk
import Papers.LowTotalDegree.BCSHalting.WeightedPartitionManuscriptFinal

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Papers.LowTotalDegree.BCSHalting
open CenterSignRounding CenterMarkovNormalized Matrix Filter
open scoped BigOperators Topology

noncomputable section

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
  {S₀ : ℕ → Type} [∀ i, Fintype (S₀ i)] [∀ i, Nonempty (S₀ i)]
  (B : ∀ i, Atoms (J₀ i) (Fin (dim i)))
  (U₀ : ∀ i, S₀ i → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))

/-- The actual normalized kernel to which the κ/64 partition theorem
applies. The outstanding premise is its bounded-class spectral estimate,
not reversibility, positivity, laziness, or transition normalization. -/
theorem actual_expanding_partition (hn : ∀ i j, (B i).p j ≠ 0)
    (ω : Ultrafilter ℕ) (hω : Tendsto id (ω : Filter ℕ) atTop) (κ : ℝ)
    (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hGap : ∀ f : WeightedInvariant.BoundedSeq J₀,
      let hW := walkReversible B U₀
      let hPos := fun i => mass_positive (B i) (hn i)
      let hSum := fun i => μ_sum (B i)
      let x := WeightedInvariant.completeClass _ hW.mass_nonneg hSum ω f
      κ * ‖x - WeightedInvariant.invariantProjection _ _ hW hSum ω x‖ ^ 2 ≤
        (1 - WeightedInvariant.completedWalk _ _ hW hPos hSum ω).reApplyInnerSelf x) :
    Nonempty (WeightedInvariant.ExpandingPartitionConclusion _ _ (walkReversible B U₀)
      (fun i => mass_positive (B i) (hn i)) ω κ) :=
  WeightedInvariant.weighted_expanding_partition _ _ (walkReversible B U₀)
    (fun i => mass_positive (B i) (hn i)) (fun i => μ_sum (B i)) ω hω
    (fun i => lazy_w_self (B i) (U₀ i)) κ hκ hκ₁ hGap

end

end HaltingLCS.CenterWalk
