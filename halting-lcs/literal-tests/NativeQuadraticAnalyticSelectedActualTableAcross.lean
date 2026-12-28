import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualTableSelected
import NativeQuadraticAnalyticSelectedActualSelectedBlock

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests
open UniformWordProjections HaltingLCSExtendTable HaltingLCSRootWords HaltingLCSCornerBoundary

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)]
variable {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
variable (U : ∀ i, Names (T i) r hr → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))
variable (Q : ∀ i, Y i → Matrix (Fin (dim i)) (Fin (dim i)) ℂ) (hQ : ∀ i, Partition (Q i)) (hne : ∀ i y, Q i y ≠ 0)

include hQ hne in
/-- The whole binary table has a bounded total column cost even on
varying tile sets. This can be charged to the selector before proving
that the chosen corner is preserved by the binary table. -/
theorem table_weighted_null
    (hmean : Tendsto (fun i => literalGlobalBudget (T i) r hr (U i)) ω (𝓝 0)) :
    Tendsto (fun i => ∑ y, mass (Q i y) * tableCornerBudget (T i) r hr (U i) (Q i y)) ω (𝓝 0) := by
  classical
  have h := (tendsto_const_nhds (x := (5 * (Fintype.card (TablePattern r) : ℝ)))).mul hmean
  rw [mul_zero] at h
  refine squeeze_zero (fun i => ?_) (fun i => table_side_local_budget (T i) r hr
    (Q i) (hQ i) (hne i) (U i)) h
  exact Finset.sum_nonneg fun y _ =>
    mul_nonneg (partition_mass_pos (hQ i) y (hne i y)).le
      (tableCornerBudget_nonneg (T i) r hr (U i) (Q i y))

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.table_weighted_null
