import ActualApproxRoots
import CornerDetectingUnary
import LiteralCoefficientBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius Topology

namespace HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCSExtendUniform HaltingLCSExtendTraceGerm HaltingLCSExtendGerm
open HaltingLCSExtendSplits HaltingLCS.DetectingSupport
open SlofstraSixRows (hsDistance)
open BaseRestrictionGap HaltingLCSCornerBoundary

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

theorem firstUnit_ne_zero : firstUnit T ≠ 0 := by
  intro he
  have h : (1 : BinaryAlgebra (TilingGenerator T.length)) = 0 :=
    congrArg (fun x : V1 T => x.val) he
  exact one_ne_zero h

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable (U₀ : JN T r hr mark → U D) (π : PairRepr (D := D) T r hr)

theorem full_rel_sq (a : Rel T) :
    hsDistance (rootValue T r hr π (relPair r hr) (relInclude T a)) 1 ^ 2 ≤
      20 * rootMean T r hr mark U₀ π := by
  let B := relBasis T
  let : Fintype (Rel T) := Fintype.ofEquiv _ B.equivFun.symm.toEquiv
  have h := relator_uniformity B (relLaw T).run (1/4) (by norm_num) (relLaw T).detects
    (1 : Matrix D D ℂ) one_ne_zero (rootValue T r hr π (relPair r hr) ∘ relInclude T)
    (by intro x y; simp only [Function.comp_apply, map_add, rootValue_add]) a
  have hconv (X : U D) : atCorner (1 : Matrix D D ℂ) ((X : Matrix D D ℂ) - 1)
      ‖(1 : Matrix D D ℂ)‖ = hsDistance X 1 := atCorner_one_eq X 1
  simp only [Function.comp_apply,hconv] at h
  rw [show (1/4 : ℝ)⁻¹ = 4 by norm_num] at h
  have hh := mul_le_mul_of_nonneg_left (rel_mean_bound T r hr mark U₀ π) (by norm_num : (0 : ℝ) ≤ 4)
  have hscale (x : ℝ) : 4 * (5 * x) = 20 * x := by ring
  rw [hscale] at hh
  exact h.trans hh

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.firstUnit_ne_zero
#print axioms HaltingLCS.LiteralTests.full_rel_sq
