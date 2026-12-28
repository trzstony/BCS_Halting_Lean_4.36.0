import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondRoots
import NativeQuadraticAnalyticSelectedActualSelectedWithTable

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open BaseRestrictionGap CornerBasisTransfer CornerWordTransport HaltingLCSCornerBoundary
open SlofstraSixRows HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm
open HaltingLCSExtendTable HaltingLCSExtendSplits HaltingLCSExtendUniform
open HaltingLCS.LiteralTests HaltingLCSRootWords

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))
variable (P : ∀ n, Names (T n) r hr → CornerUnitary (Q n))
variable (ε : ℕ → ℝ) (hε : Tendsto ε ω (𝓝 0)) (hε0 : ∀ i, 0 ≤ ε i)
variable (hpol : ∀ i a, ‖(V i a).val * Q i - (P i a).val‖ / ‖Q i‖ ≤ ε i)

def compressedName (i : ℕ) (a : Names (T i) r hr) := cornerUnitary (B i) (P i a)

include hQ hQQ hne hε hε0 hpol in
theorem name_polars_tendsto
    (w z : ∀ n, List (Names (T n) r hr)) (L : ℕ)
    (hlen : ∀ n, (w n).length + (z n).length ≤ L)
    (hAmbient : Tendsto (fun n => atCorner (Q n) (((w n).map (V n)).prod.val -
      ((z n).map (V n)).prod.val) ‖Q n‖) ω (𝓝 0)) :
    Tendsto (fun n => hsDistance (((w n).map (compressedName T r hr dim Q B P n)).prod)
      (((z n).map (compressedName T r hr dim Q B P n)).prod)) ω (𝓝 0) := by
  have h := hAmbient.add (hε.const_mul (L : ℝ))
  simp only [mul_zero,add_zero] at h
  refine squeeze_zero (fun _ => TracialUnitaryQuotient.distance_nonneg _ _) (fun n => ?_) h
  exact (relative_word_distance (hQ n) (hQQ n) (hne n) (B n) (V n) (P n)
    (w n) (z n) (ε n) (hpol n)).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen n) (hε0 n)))

variable (hTab : Tendsto (fun i => tableCornerBudget (T i) r hr (V i) (Q i)) ω (𝓝 0))

include hQ hQQ hne hε hε0 hpol hTab in
theorem compressed_table_mul (g h : Table r) :
    Tendsto (fun n => hsDistance
      (compressedName T r hr dim Q B P n (.binary (g*h)))
      (compressedName T r hr dim Q B P n (.binary g) *
        compressedName T r hr dim Q B P n (.binary h))) ω (𝓝 0) := by
  have hbudget := (Real.continuous_sqrt.tendsto 0).comp hTab
  rw [Real.sqrt_zero] at hbudget
  have hb : Tendsto (fun i => atCorner (Q i) (tableDifference (T i) r hr (V i)
      (.inl (g,h))) ‖Q i‖) ω (𝓝 0) :=
    squeeze_zero (fun i => by unfold atCorner; positivity)
      (fun i => table_side_bound (T i) r hr (V i) (Q i) (.inl (g,h))) hbudget
  have hL := name_polars_tendsto ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol
    (fun _ => [.binary g,.binary h]) (fun _ => [.binary (g*h)]) 3 (by intro n; simp)
    (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      tableDifference,tableSides] using hb)
  rw [show (fun n => hsDistance (compressedName T r hr dim Q B P n (.binary (g*h))) (compressedName T r hr dim Q B P n (.binary g) * compressedName T r hr dim Q B P n (.binary h))) = _ from funext (fun n => hsDistance_symm _ _)]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using hL

include hQ hQQ hne hε hε0 hpol hTab in
theorem compressed_table_overlap (p : TopPair r) :
    Tendsto (fun n => hsDistance
      (compressedName T r hr dim Q B P n (.binary (elementaryTable r p)))
      (compressedName T r hr dim Q B P n
        (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1))) ω (𝓝 0) := by
  have hbudget := (Real.continuous_sqrt.tendsto 0).comp hTab
  rw [Real.sqrt_zero] at hbudget
  have hb : Tendsto (fun i => atCorner (Q i) (tableDifference (T i) r hr (V i)
      (.inr p)) ‖Q i‖) ω (𝓝 0) :=
    squeeze_zero (fun i => by unfold atCorner; positivity)
      (fun i => table_side_bound (T i) r hr (V i) (Q i) (.inr p)) hbudget
  have hL := name_polars_tendsto ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol
    (fun _ => [.binary (elementaryTable r p)])
    (fun _ => [.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1]) 2 (by intro n; simp)
    (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      tableDifference,tableSides] using hb)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using hL

include hQ hQQ hne hε hε0 hpol hTab in
theorem compressed_table_one :
    Tendsto (fun n => hsDistance (compressedName T r hr dim Q B P n (.binary (1 : Table r))) 1)
      ω (𝓝 0) := by
  have hh := compressed_table_mul ω T r hr dim Q hQ hQQ hne B V P ε hε hε0 hpol hTab 1 1
  have hid (i : ℕ) :
      let z := compressedName T r hr dim Q B P i (.binary (1 : Table r))
      hsDistance z (z*z) = hsDistance z 1 := by
    dsimp only
    let z := compressedName T r hr dim Q B P i (.binary (1 : Table r))
    simpa only [mul_one,hsDistance_symm] using hsDistance_left z 1 z
  simpa only [one_mul,hid] using hh

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.compressed_table_mul
#print axioms HaltingLCS.QuadraticSelected.compressed_table_overlap
#print axioms HaltingLCS.QuadraticSelected.compressed_table_one
