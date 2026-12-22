import ActualRoundRoots
import ActualPatternDefects
import NormalizedTiling

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Topology Matrix.Norms.Frobenius

/-! The marker estimate retains the limiting squared threshold 1/4.
The periodic transfer takes exactly the rounded data, independently
of the lower-level law used to obtain them. -/
namespace HaltingLCS.NativeBasisParametricJoint

open Filter Matrix Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows (hsDistance hsDistance_triangle)
open HaltingLCS.DesignatedCorner

noncomputable section

theorem marker_deficit_of_sq_approximation {ι : Type} (ω : Filter ι) (dim : ι → ℕ)
    (X Y : ∀ i, unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (bound : ι → ℝ) (hb : Tendsto bound ω (𝓝 0))
    (hXY : ∀ i, hsDistance (X i) (Y i) ^ 2 ≤ bound i)
    (hX : ∀ᶠ i in ω, 1 / 2 ≤ hsDistance (X i) 1) :
    Tendsto (fun i => max 0 (1 / 4 - hsDistance (Y i) 1 ^ 2)) ω (𝓝 0) := by
  let η := fun i => hsDistance (X i) (Y i)
  have hη : Tendsto η ω (𝓝 0) := HaltingLCSExtendUniform.tendsto_of_sq_bound
    (fun i => TracialUnitaryQuotient.distance_nonneg (X i) (Y i)) hXY hb
  apply squeeze_zero' (Eventually.of_forall fun _ => le_max_left _ _) ?_ hη
  filter_upwards [hX] with i hi
  apply max_le (TracialUnitaryQuotient.distance_nonneg (X i) (Y i))
  let b := hsDistance (Y i) 1
  have ht := hsDistance_triangle (X i) (Y i) 1
  change 1 / 4 - b ^ 2 ≤ η i
  change hsDistance (X i) 1 ≤ η i + b at ht
  nlinarith only [hi, ht, sq_nonneg (b - 1 / 2)]

/-- The exact statement of the selected-corner periodic transfer, with
the rank fixed. This is an argument to the downstream bridge, not a
new axiom. -/
def RoundedPeriodicTransfer (r : ℕ) (hr : 4 < r) : Prop :=
  ∀ (Ω : Ultrafilter ℕ) (T : ℕ → Wang.TileSet)
    (marks : ∀ i, Finset (Fin (T i).length)) (dim : ℕ → ℕ)
    (U : ∀ i, LiteralTests.JN (T i) r hr (marks i) →
      unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
    (π : ∀ i, LiteralTests.PairRepr (D := Fin (dim i)) (T i) r hr),
    (∀ i, 0 < dim i) →
    Tendsto (fun i => LiteralTests.rootMean (T i) r hr (marks i) (U i) (π i))
      (Ω : Filter ℕ) (𝓝 0) →
    (Ω : Filter ℕ) ≤ atTop → 10^(12 : ℕ) ≤ r →
    Tendsto (fun i => max 0
      (1 / 4 - hsDistance (LiteralTests.replacedMarker (T i) r hr (marks i) (π i)) 1 ^ 2))
      (Ω : Filter ℕ) (𝓝 0) →
    ∀ᶠ i in (Ω : Filter ℕ), HasDesignatedPeriodicTiling (T i) (marks i)

end
end HaltingLCS.NativeBasisParametricJoint

#print axioms HaltingLCS.NativeBasisParametricJoint.marker_deficit_of_sq_approximation
