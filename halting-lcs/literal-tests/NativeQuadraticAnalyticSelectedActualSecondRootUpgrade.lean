import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSelectedUniformResiduals
import NativeQuadraticAnalyticSelectedActualSecondRoots

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendCornerGerm HaltingLCSExtendUniform
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary CornerBasisTransfer CornerWordTransport BaseRestrictionGap

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))
variable (P : ∀ n, Root r hr → V2 (T n) → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i q a, ‖(namedRoot (T i) r hr (V i) q a).val * Q i - (P i q a).val‖ / ‖Q i‖ ≤ ε i)
variable (β : ℕ → ℝ) (hβ : Tendsto β ω (𝓝 0)) (hβ0 : ∀ i, 0 ≤ β i)
variable (hRoot : ∀ i q a, boundary (Q i) ‖Q i‖ (namedRoot (T i) r hr (V i) q a) ≤ β i)
variable (hAdd : ∀ i q a b, namedRoot (T i) r hr (V i) q (a+b) =
  namedRoot (T i) r hr (V i) q a * namedRoot (T i) r hr (V i) q b)
variable (hZero : ∀ i q, namedRoot (T i) r hr (V i) q 0 = 1)
variable (hLit : Tendsto (fun i => literalCornerBudget (T i) r hr (V i) (Q i)) ω (𝓝 0))
variable (hChain : ∀ p : Chain r hr, Tendsto
  (fun i => chainCornerBudget (T i) r hr (V i) (Q i) p) ω (𝓝 0))

include hne hβ hβ0 hRoot hAdd hLit in
theorem selected_actual_compat_tendsto (p : Compat r hr) (a b : ∀ n, V2 (T n)) :
    Tendsto (fun n => cornerComm (Q n) (namedRoot (T n) r hr (V n) p.val.1 (a n))
      (namedRoot (T n) r hr (V n) p.val.2 (b n))) ω (𝓝 0) := by
  apply tendsto_of_sq_bound (fun i => by unfold cornerComm atCorner; positivity)
    (fun i => actual_compat_uniform_sq (T i) r hr (V i) (Q i) (hne i) (β i)
      (hβ0 i) (hRoot i) (hAdd i) p (a i) (b i))
  have ht := ((((hLit.const_mul (10 * (Fintype.card (Compat r hr) : ℝ))).add
    ((hβ.pow 2).const_mul 32)).const_mul 256).add (hβ.const_mul 18496))
  simpa only [cornerCompatLoss,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using ht

include hne hβ hβ0 hRoot hAdd hLit hChain in
theorem selected_actual_chain_tendsto (p : Chain r hr) (a b : ∀ n, V1 (T n)) :
    Tendsto (fun n => cornerMult (Q n)
      (namedRoot (T n) r hr (V n) (chainLeft r hr p) (firstInclude (T n) (a n)))
      (namedRoot (T n) r hr (V n) (chainRight r hr p) (firstInclude (T n) (b n)))
      (namedRoot (T n) r hr (V n) (chainOut r hr p) (coefficientProduct 2 2 (a n) (b n)))) ω (𝓝 0) := by
  apply tendsto_of_sq_bound (fun i => by unfold cornerMult atCorner; positivity)
    (fun i => actual_chain_uniform_sq (T i) r hr (V i) (Q i) (hne i) (β i)
      (hβ0 i) (hRoot i) (hAdd i) p (a i) (b i))
  have hC := (((hLit.const_mul (10 * (Fintype.card (Compat r hr) : ℝ))).add
    ((hβ.pow 2).const_mul 32)).const_mul 256).add (hβ.const_mul 18496)
  have hM := (((hChain p).const_mul 2).add ((hβ.pow 2).const_mul 32)).const_mul 16
  have ht := hM.add (((hC.sqrt.const_mul 8).add (hβ.const_mul 184)).const_mul 25)
  simpa only [cornerMultLoss,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero,mul_zero,add_zero] using ht

def selectedActualSecondRootData :
    CornerRoots ω (fun i => rank (B i)) (fun i => V1 (T i)) (fun i => V2 (T i)) (manuscriptGeometry r hr) :=
  actualSecondRoots ω T r hr dim Q hQ hQQ hne B
    (fun i => namedRoot (T i) r hr (V i)) P ε hε hpol hε0 hZero hAdd
    (selected_actual_compat_tendsto ω T r hr dim Q hne V β hβ hβ0 hRoot hAdd hLit)
    (selected_actual_chain_tendsto ω T r hr dim Q hne V β hβ hβ0 hRoot hAdd hLit hChain)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.selectedActualSecondRootData
