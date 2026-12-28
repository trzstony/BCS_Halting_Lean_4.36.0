import NativeQuadraticAnalyticSelectedSpec
import ActualPolarWords
import NativeQuadraticAnalyticSelectedActualApproxRoots
import Papers.LowTotalDegree.BCSHalting.HaltingLCSExtendCornerGerm

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCSExtendSplits HaltingLCSExtendCornerGerm HaltingLCSExtendUniform
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport HaltingLCSCornerBoundary
open CornerBasisTransfer CornerWordTransport BaseRestrictionGap SlofstraSixRows

noncomputable section
variable {ι : Type} (ω : Filter ι) (T : ι → Spec)
variable (r : ℕ) (hr : 4 < r) (dim : ι → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ) (hQ : ∀ n, (Q n).IsHermitian) (hQQ : ∀ n, Q n * Q n = Q n)
variable (hne : ∀ n, Q n ≠ 0) (B : ∀ n, CornerCoordinates (Q n))
variable (X : ∀ n, Root r hr → V2 (T n) → U (Fin (dim n)))
variable (P : ∀ n, Root r hr → V2 (T n) → CornerUnitary (Q n))

def compressedRoot (n : ι) (i j : Index r) (a : V2 (T n)) : U (Fin (rank (B n))) := by
  classical
  exact if h : (manuscriptGeometry r hr).Allowed i j then cornerUnitary (B n) (P n ⟨(i,j),h⟩ a) else 1

theorem compressedRoot_at (n : ι) (q : Root r hr) (a : V2 (T n)) :
    compressedRoot T r hr dim Q B P n q.val.1 q.val.2 a = cornerUnitary (B n) (P n q a) := by
  simp [compressedRoot, q.property]

variable (ε : ι → ℝ)
variable (hε : Tendsto ε ω (𝓝 0))
variable (hpol : ∀ n q a, ‖(X n q a : Matrix (Fin (dim n)) (Fin (dim n)) ℂ) * Q n - (P n q a).val‖ / ‖Q n‖ ≤ ε n)

include hQ hQQ hne hε hpol in
theorem relative_polars_tendsto
    (w z : ∀ n, List (Root r hr × V2 (T n))) (L : ℕ)
    (hlen : ∀ n, (w n).length + (z n).length ≤ L)
    (hnon : ∀ n, 0 ≤ ε n)
    (hAmbient : Tendsto (fun n => atCorner (Q n)
      (((w n).map fun t => X n t.1 t.2).prod.val -
       ((z n).map fun t => X n t.1 t.2).prod.val) ‖Q n‖) ω (𝓝 0)) :
    Tendsto (fun n => hsDistance
      (((w n).map fun t => cornerUnitary (B n) (P n t.1 t.2)).prod)
      (((z n).map fun t => cornerUnitary (B n) (P n t.1 t.2)).prod)) ω (𝓝 0) := by
  have h := hAmbient.add (hε.const_mul (L : ℝ))
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero (fun _ => TracialUnitaryQuotient.distance_nonneg _ _) (fun n => ?_) h
  exact (relative_word_distance (hQ n) (hQQ n) (hne n) (B n)
    (fun t : Root r hr × V2 (T n) => X n t.1 t.2)
    (fun t : Root r hr × V2 (T n) => P n t.1 t.2)
    (w n) (z n) (ε n) (fun t => hpol n t.1 t.2)).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen n) (hnon n)))

variable (hnon : ∀ n, 0 ≤ ε n)
variable (hzero : ∀ n q, X n q 0 = 1)
variable (hadd : ∀ n q a b, X n q (a+b) = X n q a * X n q b)
variable (hcomm : ∀ (q : Compat r hr) (a b : ∀ n, V2 (T n)),
    Tendsto (fun n => cornerComm (Q n) (X n q.val.1 (a n)) (X n q.val.2 (b n))) ω (𝓝 0))
variable (hmul : ∀ (q : Chain r hr) (a b : ∀ n, V1 (T n)),
    Tendsto (fun n => cornerMult (Q n)
      (X n (chainLeft r hr q) (firstInclude (T n) (a n))) (X n (chainRight r hr q) (firstInclude (T n) (b n)))
      (X n (chainOut r hr q) (coefficientProduct 2 2 (a n) (b n)))) ω (𝓝 0))

/-- A fixed chosen corner and its common polar factors produce the
second tracial approximation. No exact finite additivity is claimed for
the compressed roots; only the original ambient roots are additive. -/
def actualSecondRoots :
    CornerRoots ω (fun n => rank (B n)) (fun n => V1 (T n)) (fun n => V2 (T n))
      (manuscriptGeometry r hr) where
  T := compressedRoot T r hr dim Q B P
  includeD n := firstInclude (T n)
  beta _ := coefficientProduct 2 2
  unit n := firstUnit (T n)
  unit_left n := firstUnit_product_left (T n)
  unit_right n := firstUnit_product_right (T n)
  zero_defect := by
    intro i j
    by_cases h : (manuscriptGeometry r hr).Allowed i j
    · let q : Root r hr := ⟨(i,j),h⟩
      have h0 : ∀ n, atCorner (Q n) ((X n q 0 : Matrix (Fin (dim n)) (Fin (dim n)) ℂ) - 1) ‖Q n‖ = 0 := by
        intro n
        simp only [hzero, OneMemClass.coe_one, sub_self, atCorner, zero_mul, norm_zero, zero_div]
      have hn := relative_polars_tendsto ω T r hr dim Q hQ hQQ hne B X P ε hε hpol
        (fun n => [(q,(0 : V2 (T n)))]) (fun _ => []) 1 (by intro n; simp) hnon
        (by simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
          OneMemClass.coe_one,h0]; exact tendsto_const_nhds)
      have hE (n : ι) : compressedRoot T r hr dim Q B P n i j 0 = cornerUnitary (B n) (P n q 0) :=
        compressedRoot_at T r hr dim Q B P n q 0
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hE] using hn
    · simp only [compressedRoot, dite_eq_right h, hsDistance, sub_self, norm_zero, zero_div]
      exact tendsto_const_nhds
  add_defect := by
    intro i j a b
    by_cases h : (manuscriptGeometry r hr).Allowed i j
    · let q : Root r hr := ⟨(i,j),h⟩
      have hn := relative_polars_tendsto ω T r hr dim Q hQ hQQ hne B X P ε hε hpol
        (fun n => [(q,a n + b n)]) (fun n => [(q,a n),(q,b n)]) 3 (by intro n; simp) hnon
        (by simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hadd,sub_self,
          atCorner,zero_mul,norm_zero,zero_div]; exact tendsto_const_nhds)
      have hE (n : ι) (v : V2 (T n)) :
          compressedRoot T r hr dim Q B P n i j v = cornerUnitary (B n) (P n q v) :=
        compressedRoot_at T r hr dim Q B P n q v
      simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hE] using hn
    · simp only [compressedRoot, dite_eq_right h, one_mul, hsDistance, sub_self, norm_zero, zero_div]
      exact tendsto_const_nhds
  comm_defect := by
    intro i j k l a b hij hkl hc
    let q : Compat r hr := ⟨(⟨(i,j),hij⟩,⟨(k,l),hkl⟩),hc.2,hc.1⟩
    have hn := relative_polars_tendsto ω T r hr dim Q hQ hQQ hne B X P ε hε hpol
      (fun n => [(q.val.1,a n),(q.val.2,b n)]) (fun n => [(q.val.2,b n),(q.val.1,a n)])
      4 (by intro n; simp) hnon
      (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,cornerComm] using hcomm q a b)
    have hI (n : ι) (v : V2 (T n)) :
        compressedRoot T r hr dim Q B P n i j v = cornerUnitary (B n) (P n q.val.1 v) :=
      compressedRoot_at T r hr dim Q B P n q.val.1 v
    have hK (n : ι) (v : V2 (T n)) :
        compressedRoot T r hr dim Q B P n k l v = cornerUnitary (B n) (P n q.val.2 v) :=
      compressedRoot_at T r hr dim Q B P n q.val.2 v
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hI,hK] using hn
  prod_defect := by
    intro i j k a b hij hjk hik
    let q : Chain r hr := ⟨(i,j,k),hij,hjk,⟨hik,hij.2.trans hjk.2⟩⟩
    let v := fun n => firstInclude (T n) (a n)
    let w := fun n => firstInclude (T n) (b n)
    let z := fun n => coefficientProduct 2 2 (a n) (b n)
    have hn := relative_polars_tendsto ω T r hr dim Q hQ hQQ hne B X P ε hε hpol
      (fun n => [(chainLeft r hr q,v n),(chainRight r hr q,w n)])
      (fun n => [(chainOut r hr q,z n),(chainRight r hr q,w n),(chainLeft r hr q,v n)])
      5 (by intro n; simp) hnon
      (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,cornerMult,mul_assoc]
        using hmul q a b)
    have hL (n : ι) (v : V2 (T n)) : compressedRoot T r hr dim Q B P n i j v =
        cornerUnitary (B n) (P n (chainLeft r hr q) v) :=
      compressedRoot_at T r hr dim Q B P n (chainLeft r hr q) v
    have hR (n : ι) (v : V2 (T n)) : compressedRoot T r hr dim Q B P n j k v =
        cornerUnitary (B n) (P n (chainRight r hr q) v) :=
      compressedRoot_at T r hr dim Q B P n (chainRight r hr q) v
    have hO (n : ι) (v : V2 (T n)) : compressedRoot T r hr dim Q B P n i k v =
        cornerUnitary (B n) (P n (chainOut r hr q) v) :=
      compressedRoot_at T r hr dim Q B P n (chainOut r hr q) v
    simp only [productDistance_eq,hL,hR,hO]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using hn

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualSecondRoots
