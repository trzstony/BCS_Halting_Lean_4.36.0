import ActualCornerErrorsProducts
import ActualCornerErrorsChain

set_option autoImplicit false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.ActualCornerErrors

open Matrix Filter
open Papers.LowTotalDegree.BCSHalting HaltingLCSCornerBoundary BaseRestrictionGap
open HaltingLCS.LiteralTests HaltingLCS.DetectingSupport

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

variable (T : Wang.TileSet) {r : ℕ} {hr : 4 < r}

local instance finiteGeneratorsComposition : Finite (TilingGenerator T.length) :=
  Finite.of_injective (FourRelatorCompiler.index T) (FourRelatorCompiler.index_injective T)

def rootBoundaryBudget (α μ : ℝ) : ℝ := Real.sqrt (512 * α ^ 2 + 64 * μ)

theorem rootBoundaryBudget_tendsto {ι : Type*} {F : Filter ι}
    (α μ : ι → ℝ) (hα : Tendsto α F (𝓝 0)) (hμ : Tendsto μ F (𝓝 0)) :
    Tendsto (fun k => rootBoundaryBudget (α k) (μ k)) F (𝓝 0) := by
  have hs : Tendsto (fun k => 512 * α k ^ 2 + 64 * μ k) F (𝓝 0) := by
    simpa using ((hα.pow 2).const_mul 512).add (hμ.const_mul 64)
  simpa [rootBoundaryBudget] using hs.sqrt

/-- Compose the boundary upgrade and the corner comparison theorem in
one of the literal allowed product patterns. Inputs are all the actual
degree-eight and degree-sixteen samples. -/
theorem actual_chain_uniform_residuals
    (e : M) (he : e ≠ 0) (hE : e.IsHermitian) (hee : e * e = e)
    (U : Root r hr → V2 T → BaseRestrictionGap.U n)
    (hU : ∀ q a b, U q (a + b) = U q a * U q b)
    {α μ μC μM : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hμC : 0 ≤ μC)
    (hSmall : ∀ q (a : V1 T), boundary e ‖e‖ (U q (firstInSecond T a)) ≤ α)
    (hMean : ∀ p : Chain r hr,
      (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
        atCorner e ((U (targetRoot p) (secondLaw T z) : M) -
          (localComm (U (leftRoot p) (firstInSecond T ((firstLaw T).run z.1)))
            (U (rightRoot p) (firstInSecond T ((firstLaw T).run z.2))) : M)) ‖e‖ ^ 2) ≤ μ)
    (p : Chain r hr)
    (hCL : (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
      𝔼 w : (firstLaw T).Seed × (firstLaw T).Seed,
      cornerComm e (U (targetRoot p) (secondLaw T z)) (U (leftRoot p) (secondLaw T w)) ^ 2) ≤ μC)
    (hCR : (𝔼 z : (firstLaw T).Seed × (firstLaw T).Seed,
      𝔼 w : (firstLaw T).Seed × (firstLaw T).Seed,
      cornerComm e (U (targetRoot p) (secondLaw T z)) (U (rightRoot p) (secondLaw T w)) ^ 2) ≤ μC)
    (hM : (𝔼 z : (firstLaw T).Seed, 𝔼 w : (firstLaw T).Seed,
      cornerMult e
        (U (leftRoot p) (firstInSecond T ((firstLaw T).run z)))
        (U (rightRoot p) (firstInSecond T ((firstLaw T).run w)))
        (U (targetRoot p) (secondLaw T (z,w))) ^ 2) ≤ μM) :
    let β := rootBoundaryBudget α μ
    (∀ a b, cornerComm e (U (targetRoot p) a) (U (leftRoot p) b) ^ 2 ≤
      256 * μC + 18496 * β) ∧
    (∀ a b, cornerComm e (U (targetRoot p) a) (U (rightRoot p) b) ^ 2 ≤
      256 * μC + 18496 * β) ∧
    ∀ a b, cornerMult e (U (leftRoot p) (firstInSecond T a))
      (U (rightRoot p) (firstInSecond T b)) (U (targetRoot p) (coefficientProduct 8 8 a b)) ^ 2 ≤
      16 * μM + 25 * (8 * Real.sqrt (256 * μC + 18496 * β) + 184 * β) := by
  classical
  let b₁ := firstBasis T
  let b₂ := Module.finBasis (ZMod 2) (V2 T)
  let _ : Fintype (V1 T) := Fintype.ofEquiv _ b₁.equivFun.symm.toEquiv
  let _ : Fintype (V2 T) := Fintype.ofEquiv _ b₂.equivFun.symm.toEquiv
  let β := rootBoundaryBudget α μ
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hboundary (q : Root r hr) (a : V2 T) : boundary e ‖e‖ (U q a) ≤ β := by
    apply (sq_le_sq₀ (boundary_nonneg e (norm_nonneg _) _) hβ).mp
    change _ ≤ (Real.sqrt (512 * α ^ 2 + 64 * μ)) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    exact actual_all_root_boundary T e he hE hee U hU hα hSmall hMean q a
  exact compatible_and_multiplication b₁ b₂ (firstLaw T).run (secondLaw T) (firstLaw T).detects
    (secondLaw_detecting T) (firstInSecond T) (coefficientProduct 8 8)
    e he (U (leftRoot p)) (U (rightRoot p)) (U (targetRoot p))
    (hU _) (hU _) (hU _) β μC μM hβ hμC
    (hboundary _) (hboundary _) (hboundary _) hCL hCR hM

end
end HaltingLCS.ActualCornerErrors
