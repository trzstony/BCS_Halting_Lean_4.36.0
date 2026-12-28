import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectedWalkTable
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1450000
open scoped Topology Matrix.Norms.Frobenius

/-! Keep the exact projection and use the original first-block walk's
canonical literal polar factors for its tower of varying sections. -/
namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors HaltingLCS.ActualSelectedBlock
open HaltingLCS.DetectingSupport
open HaltingLCSExtendSplits HaltingLCSExtendInput HaltingLCSExtendGerm HaltingLCSExtendCornerGerm
open CornerBasisTransfer CornerWordTransport CornerCoordinateMatrix
open ParabolicFromExtension (color)
open EffectiveConjugationError SlofstraSixRows

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)

variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → BaseRestrictionGap.U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
variable (hd : ∀ i, 0 < dim i)
variable (hMean : Tendsto (fun i => rootMean (T i) r hr (mark i) (U₀ i) (π i)) (Ω : Filter ℕ) (𝓝 0))
local notation "nd" => actualAmplificationNeed T
local notation "dd" => dimensions dim nd
local notation "V" => actualAmplifiedAssignment T r hr mark dim nd U₀ π
local notation "walk" => actualAmplifiedFirstWalk Ω T r hr mark dim U₀ π hd hMean
local notation "PP" => GermFirstBlock.FirstPairs r

include hd hMean in
theorem actual_walk_polar_edit
    (Q : ∀ i, Matrix (Fin (dd i)) (Fin (dd i)) ℂ)
    (P₀ : ∀ i, Names (T i) r hr → CornerUnitary (Q i))
    (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i * Q i = Q i)
    (p : ℕ → ℝ) (hP : ∀ (i : ℕ) (x : Names (T i) r hr),
      ‖(V i x).val * Q i - (P₀ i x).val‖ / ‖Q i‖ ≤ p i)
    (i : ℕ) (s : GermFirstBlock.FirstPairs r × V1 (T i)) :
    ‖(show Matrix (Fin (dd i)) (Fin (dd i)) ℂ from (walk i s).val) * Q i -
        (actualWalkPolar T r hr Q P₀ i s).val‖ /
      Real.sqrt (Q i).trace.re ≤ p i := by
  rw [actual_first_walk_literal Ω T r hr mark dim U₀ π hd hMean i s]
  have he : ‖Q i‖ = Real.sqrt (Q i).trace.re := by
    rw [frobenius_eq_sqrt_trace, (hQ i).eq, hQQ i]
  rw [← he]
  exact hP i _

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_walk_polar_edit
