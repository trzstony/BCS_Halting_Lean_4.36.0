import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualPermutationAcross

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.ActualCornerErrors CenterSignRounding
open HaltingGroupWitness (value)
open HaltingLCSExtendUniform HaltingLCSCornerBoundary

noncomputable section
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
  {S : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
  (A : ∀ i, Atoms (J i) (Fin (dim i)))
  (P : ∀ i, S i → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
  (hA : ∀ i j, (A i).p j ≠ 0) (ω : Ultrafilter ℕ) {κ : ℝ}
  (D : ActualCenterConclusion A P hA ω (κ := κ))
  (tiles : ℕ → Spec) (r : ℕ) (hr : 4 < r)
  (mark : ∀ i, Mark (tiles i))
  (U : ∀ i, Names (tiles i) r hr → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))

local notation "Q" => liveProjection A P hA ω D

/-- Keep the live-label Fintype selected by the center model, so later
specializations do not inadvertently reenumerate the same finite fiber. -/
def liveExtraMean (extra : ∀ i, LiveLabel A P hA ω D i → ℝ) (i : ℕ) : ℝ :=
  ∑ k, mass (Q i k) * extra i k

/-- Charge both table and permutation column costs along with other local
energy penalties in the same selection. No lower bound on the chosen
corner's mass is needed and no separate corner is selected. -/
theorem choose_actual_center_block_with_table_and_perm
    (extra : ∀ i, LiveLabel A P hA ω D i → ℝ) (he : ∀ i k, 0 ≤ extra i k)
    (hLiteral : Tendsto (fun i => literalGlobalBudget (tiles i) r hr (U i)) ω (𝓝 0))
    (hExtra : Tendsto (liveExtraMean A P hA ω D extra) ω (𝓝 0))
    (ζ : ℕ → ℝ) (hζ : Tendsto ζ ω (𝓝 0))
    (hW : ∀ᶠ i in (ω : Filter ℕ), 1 / 4 - ζ i ≤
      markerGlobal (value (U i) (markerWord (tiles i) r hr (mark i)))) :
    ∃ chosen : ∀ i, LiveLabel A P hA ω D i,
      (∀ᶠ i in (ω : Filter ℕ), (chosen i).val ≠ none ∧
        1 / 8 ≤ markerAt (Q i (chosen i)) (value (U i) (markerWord (tiles i) r hr (mark i))) ∧
        WeightedCutIteration.Expands (CenterMarkovNormalized.μ (A i))
          (fun S => WeightedCutBoundary.boundary (CenterMarkovNormalized.w (A i) (P i))
            (WeightedCutGlobal.cutBits S)) (κ / 64) (WeightedPartitionFixed.fiber (D.label i) (chosen i).val)) ∧
      Tendsto (fun i => actualBoundary A P hA ω D i (chosen i).val /
        WeightedAlmostErgodic.cutMass (CenterMarkovNormalized.μ (A i))
          (WeightedPartitionVarianceSum.bits (D.label i) (chosen i).val)) ω (𝓝 0) ∧
      Tendsto (fun i => literalCornerBudget (tiles i) r hr (U i) (Q i (chosen i))) ω (𝓝 0) ∧
      (∀ p : Chain r hr, Tendsto (fun i => chainCornerBudget (tiles i) r hr (U i) (Q i (chosen i)) p) ω (𝓝 0)) ∧
      Tendsto (fun i => tableCornerBudget (tiles i) r hr (U i) (Q i (chosen i))) ω (𝓝 0) ∧
      Tendsto (fun i => permCornerBudget (tiles i) r hr (U i) (Q i (chosen i))) ω (𝓝 0) ∧
      Tendsto (fun i => extra i (chosen i)) ω (𝓝 0) := by
  let C (i : ℕ) (k : LiveLabel A P hA ω D i) :=
    permCornerBudget (tiles i) r hr (U i) (Q i k)
  have hC0 (i k) : 0 ≤ C i k := permCornerBudget_nonneg (tiles i) r hr (U i) (Q i k)
  have hC := perm_weighted_null (ω : Filter ℕ) tiles r hr U Q
    (livePartition A P hA ω D) (fun _ k => k.property) hLiteral
  have hBoth : Tendsto (fun i => ∑ k, mass (Q i k) * (C i k + extra i k)) ω (𝓝 0) := by
    simp only [mul_add, Finset.sum_add_distrib]
    simpa only [zero_add,liveExtraMean,C] using hC.add hExtra
  obtain ⟨chosen, hg, hb, hl, hc, htable, hboth⟩ :=
    choose_actual_center_block_with_table A P hA ω D tiles r hr mark U
      (fun i k => C i k + extra i k) (fun i k => add_nonneg (hC0 i k) (he i k))
      hLiteral hBoth ζ hζ hW
  refine ⟨chosen,hg,hb,hl,hc,htable,?_,?_⟩
  · exact squeeze_zero (fun i => hC0 i _) (fun i => le_add_of_nonneg_right (he i _)) hboth
  · exact squeeze_zero (fun i => he i _) (fun i => le_add_of_nonneg_left (hC0 i _)) hboth

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.choose_actual_center_block_with_table_and_perm
