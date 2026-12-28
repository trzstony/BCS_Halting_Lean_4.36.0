import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondTable
import NativeQuadraticAnalyticSelectedActualPermutationUniform

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCSCornerBoundary CornerBasisTransfer CornerWordTransport
open HaltingLCS.LiteralTests HaltingLCSRootWords HaltingLCSExtendTable
open SlofstraSixRows BaseRestrictionGap

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))
variable (P : ∀ n, Names (T n) r hr → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i a, ‖(V i a).val * Q i - (P i a).val‖ / ‖Q i‖ ≤ ε i)

include hQ hQQ hne hε hε0 hpol in
theorem compressed_perm_tendsto (σ : Permutations r) (p : Root r hr) (a : ∀ n, V1 (T n))
    (hA : Tendsto (fun n => atCorner (Q n) (permutationDifference (T n) r hr (V n) σ p (a n)) ‖Q n‖)
      ω (𝓝 0)) :
    let C := fun n => compressedName T r hr dim Q B P n (.binary (permTable r σ))
    let X := fun n => compressedName T r hr dim Q B P n
      (.root p.val.1 p.val.2 p.property (firstInclude (T n) (a n)).val)
    let Y := fun n => compressedName T r hr dim Q B P n
      (.root (relabelRoot r hr σ p).val.1 (relabelRoot r hr σ p).val.2
        (relabelRoot r hr σ p).property (firstInclude (T n) (a n)).val)
    Tendsto (fun n => hsDistance (C n * X n * (C n)⁻¹) (Y n)) ω (𝓝 0) := by
  let c (n : ℕ) : Names (T n) r hr := .binary (permTable r σ)
  let x (n : ℕ) : Names (T n) r hr := .root p.val.1 p.val.2 p.property (firstInclude (T n) (a n)).val
  let y (n : ℕ) : Names (T n) r hr := .root (relabelRoot r hr σ p).val.1 (relabelRoot r hr σ p).val.2
      (relabelRoot r hr σ p).property (firstInclude (T n) (a n)).val
  let f := compressedName T r hr dim Q B P
  change Tendsto (fun n => hsDistance (f n (c n) * f n (x n) * (f n (c n))⁻¹) (f n (y n))) ω (𝓝 0)
  have ht := name_polars_tendsto ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol
    (fun n => [c n,x n]) (fun n => [y n,c n]) 4 (by intro n; simp)
    (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      permutationDifference,permutationSides,c,x,y] using hA)
  have he (n : ℕ) :
      hsDistance (f n (c n) * f n (x n) * (f n (c n))⁻¹) (f n (y n)) =
        hsDistance (f n (c n) * f n (x n)) (f n (y n) * f n (c n)) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      (hsDistance_right (f n (c n)) (f n (c n) * f n (x n) * (f n (c n))⁻¹) (f n (y n))).symm
  simp_rw [he]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using ht

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.compressed_perm_tendsto
