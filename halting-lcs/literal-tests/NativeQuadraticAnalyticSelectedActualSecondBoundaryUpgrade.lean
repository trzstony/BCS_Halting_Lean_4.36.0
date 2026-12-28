import NativeQuadraticAnalyticSelectedActualCornerErrorsComposition
import NativeQuadraticAnalyticSelectedActualCornerErrorsProducts
import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondRootUpgrade

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3800
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary BaseRestrictionGap

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r) (V : Names T r hr → U n)

def totalChainCornerBudget (e : M) : ℝ := ∑ p : Chain r hr, chainCornerBudget T r hr V e p

theorem totalChainCornerBudget_nonneg (e : M) : 0 ≤ totalChainCornerBudget T r hr V e :=
  sum_nonneg fun p _ => chainCornerBudget_nonneg T r hr V e p

theorem totalChainCornerBudget_ge (e : M) (p : Chain r hr) :
    chainCornerBudget T r hr V e p ≤ totalChainCornerBudget T r hr V e :=
  single_le_sum (fun q _ => chainCornerBudget_nonneg T r hr V e q) (mem_univ p)

theorem actual_named_v2_boundary (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e*e = e)
    (hAdd : ∀ p a b, namedRoot T r hr V p (a+b) =
      namedRoot T r hr V p a * namedRoot T r hr V p b)
    (α : ℝ) (hα : 0 ≤ α)
    (hFirst : ∀ p (a : V1 T), boundary e ‖e‖ (namedRoot T r hr V p (firstInclude T a)) ≤ α)
    (p : Root r hr) (a : V2 T) :
    boundary e ‖e‖ (namedRoot T r hr V p a) ≤
      rootBoundaryBudget α (totalChainCornerBudget T r hr V e) := by
  let X := namedRoot T r hr V
  have hMean (q : Chain r hr) :
      (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
        atCorner e ((X (targetRoot q) (secondLaw T z) : M) -
          (localComm (X (leftRoot q) (firstInSecond T ((firstLaw T).run z.1)))
            (X (rightRoot q) (firstInSecond T ((firstLaw T).run z.2))) : M)) ‖e‖ ^ 2) ≤
          totalChainCornerBudget T r hr V e := by
    have hw := totalChainCornerBudget_ge T r hr V e q
    apply le_trans _ hw
    unfold chainCornerBudget
    apply Finset.expect_le_expect
    intro z _
    have hdiff : ((X (targetRoot q) (secondLaw T z) : M) -
          (localComm (X (leftRoot q) (firstInSecond T ((firstLaw T).run z.1)))
            (X (rightRoot q) (firstInSecond T ((firstLaw T).run z.2))) : M)) =
        -(chainDifference T r hr V q z.1 z.2) := by
      unfold chainDifference
      rw [neg_sub]
      exact rfl
    rw [hdiff,atCorner_neg]
  have hB := actual_all_root_boundary T e he hE hee X hAdd hα hFirst hMean p a
  have hs : 0 ≤ 512 * α ^ 2 + 64 * totalChainCornerBudget T r hr V e := by
    have h := totalChainCornerBudget_nonneg T r hr V e
    positivity
  exact (Real.le_sqrt (boundary_nonneg e (norm_nonneg e) _) hs).mpr hB

theorem total_chain_null (ω : Filter ℕ) (tiles : ℕ → Spec) (k : ℕ) (hk : 4 < k)
    (dim : ℕ → ℕ) (U : ∀ i, Names (tiles i) k hk → U (Fin (dim i)))
    (Q : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
    (h : ∀ p : Chain k hk, Tendsto (fun i => chainCornerBudget (tiles i) k hk (U i) (Q i) p) ω (𝓝 0)) :
    Tendsto (fun i => totalChainCornerBudget (tiles i) k hk (U i) (Q i)) ω (𝓝 0) := by
  unfold totalChainCornerBudget
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.univ : Finset (Chain k hk)) fun p _ => h p)

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_named_v2_boundary
#print axioms HaltingLCS.QuadraticSelected.total_chain_null
