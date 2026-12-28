import NativeQuadraticAnalyticSelectedActualApproxRoots
import NativeQuadraticAnalyticSelectedSpec
import GermRootCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.AuxiliaryGap.GermRootCoordinates
open HaltingLCSExtendSplits HaltingLCSExtendTraceGerm HaltingLCSExtendGerm
open BaseRestrictionGap

noncomputable section
variable (Ω : Ultrafilter ℕ)
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ n, Mark (T n)) (dim : ℕ → ℕ)
variable (U₀ : ∀ n, JN (T n) r hr (mark n) → U (Fin (dim n)))
variable (π : ∀ n, PairRepr (D := Fin (dim n)) (T n) r hr) (hd : ∀ n, 0 < dim n)

local instance finiteFirstSpace (n : ℕ) : Fintype (V1 (T n)) :=
  Fintype.ofEquiv _ (firstBasis (T n)).equivFun.symm.toEquiv

abbrev firstApprox
    (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) (Ω : Filter ℕ) (𝓝 0)) :=
  actualApproxRoots (Ω : Filter ℕ) T r hr mark dim U₀ π hd hMean

theorem firstApprox_unit_nonzero
    (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) (Ω : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (Ω : Filter ℕ), (firstApprox Ω T r hr mark dim U₀ π hd hMean).unit n ≠ 0 := by
  apply Eventually.of_forall
  intro n
  exact firstUnit_ne_zero (T n)

set_option linter.defProp false in
def actual_rounded_spectral_input
    (hMean : Tendsto (fun n => rootMean (T n) r hr (mark n) (U₀ n) (π n)) (Ω : Filter ℕ) (𝓝 0)) :=
  @actual_germ_spectral_input_from_nonzero r hr (fun n => V1 (T n)) (fun n => V2 (T n))
    (finiteFirstSpace T) _ _ _ _ dim Ω (firstApprox Ω T r hr mark dim U₀ π hd hMean)
    (firstApprox_unit_nonzero Ω T r hr mark dim U₀ π hd hMean)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_rounded_spectral_input
