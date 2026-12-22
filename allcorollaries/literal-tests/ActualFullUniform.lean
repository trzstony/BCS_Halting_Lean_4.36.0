import ActualPatternMean
import CornerDetectingAssembly
import CornerDetectingLimit

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.LiteralTests
open Matrix Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows (hsDistance)
open HaltingLCSExtendUniform HaltingLCSCornerBoundary
open HaltingLCS.DetectingSupport

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
variable (U : JN T r hr mark → unitary (Matrix D D ℂ))
variable (π : PairRepr (D := D) T r hr)

def commBudget : ℝ := (5 * Fintype.card (Compat r hr) : ℝ) * rootMean T r hr mark U π
def multBudget : ℝ := (5 * Fintype.card (Chain r hr) : ℝ) * rootMean T r hr mark U π

omit [Nonempty D] in
theorem rootMean_nonneg : 0 ≤ rootMean T r hr mark U π :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Rat.cast_nonneg.mpr (seedWeight_pos r hr _ _ _ s).le) (sq_nonneg _)

omit [Nonempty D] in
theorem commBudget_nonneg : 0 ≤ commBudget T r hr mark U π :=
  mul_nonneg (by positivity) (rootMean_nonneg T r hr mark U π)

omit [Nonempty D] in
theorem boundary_one (X : unitary (Matrix D D ℂ)) :
    boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ X = 0 := by
  simp [boundary]

theorem full_comm_sq (q : Compat r hr) (a b : V2 T) :
    hsDistance (rootValue T r hr π q.val.1 a * rootValue T r hr π q.val.2 b)
      (rootValue T r hr π q.val.2 b * rootValue T r hr π q.val.1 a) ^ 2 ≤
      256 * commBudget T r hr mark U π := by
  let X := rootValue T r hr π q.val.1
  let Y := rootValue T r hr π q.val.2
  let B := (coefficientCoordinates T).symm
  let : Fintype (V2 T) := Fintype.ofEquiv _ B.toEquiv
  have hb (Z : unitary (Matrix D D ℂ)) :
      boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ Z ≤ 0 :=
    (boundary_one Z).le
  have ht := commutation_two_variables ((Pi.basisFun (ZMod 2) (Fin (Dim T))).map B)
    (secondLaw T) (1/16) (by norm_num) (secondLaw_detecting T) (1 : Matrix D D ℂ) one_ne_zero
    X Y 0 0 (fun a => hb _) (fun a => hb _)
    (by intro x y; simp [X, rootValue_add, atCorner]) (by intro x y; simp [Y, rootValue_add, atCorner]) a b
  simp only [atCorner_one_eq] at ht
  norm_num at ht
  have hm := comm_pattern_mean_bound T r hr mark U π q
  rw [← Finset.univ_product_univ, Finset.expect_product] at hm
  change _ ≤ 256 * (𝔼 z : S2 T, 𝔼 w : S2 T,
    hsDistance (X (secondLaw T z) * Y (secondLaw T w))
      (Y (secondLaw T w) * X (secondLaw T z)) ^ 2) at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

theorem full_mul_sq (q : Chain r hr) (a b : V1 T) :
    hsDistance (rootValue T r hr π (chainLeft r hr q) (firstInclude T a) *
      rootValue T r hr π (chainRight r hr q) (firstInclude T b))
      (rootValue T r hr π (chainOut r hr q) (coefficientProduct 8 8 a b) *
        rootValue T r hr π (chainRight r hr q) (firstInclude T b) *
        rootValue T r hr π (chainLeft r hr q) (firstInclude T a)) ^ 2 ≤
      16 * multBudget T r hr mark U π + 25 * (8 * Real.sqrt (256 * commBudget T r hr mark U π)) := by
  let qL : Compat r hr := ⟨(chainOut r hr q, chainLeft r hr q),
    (chainOut r hr q).property.1.symm, (chainLeft r hr q).property.1⟩
  let qR : Compat r hr := ⟨(chainOut r hr q, chainRight r hr q),
    (chainRight r hr q).property.1.symm, (chainOut r hr q).property.1⟩
  let X := rootValue T r hr π (chainLeft r hr q)
  let Y := rootValue T r hr π (chainRight r hr q)
  let Z := rootValue T r hr π (chainOut r hr q)
  let B := (coefficientCoordinates T).symm
  let : Fintype (V1 T) := Fintype.ofEquiv _ (firstBasis T).equivFun.symm.toEquiv
  let : Fintype (V2 T) := Fintype.ofEquiv _ B.toEquiv
  have hL := comm_pattern_mean_bound T r hr mark U π qL
  have hR := comm_pattern_mean_bound T r hr mark U π qR
  have hM := mul_pattern_mean_bound T r hr mark U π q
  rw [← Finset.univ_product_univ, Finset.expect_product] at hL hR hM
  have hBound (A : unitary (Matrix D D ℂ)) :
      boundary (1 : Matrix D D ℂ) ‖(1 : Matrix D D ℂ)‖ A ≤ 0 := (boundary_one A).le
  have hu := compatible_and_multiplication (firstBasis T)
    ((Pi.basisFun (ZMod 2) (Fin (Dim T))).map B) (firstLaw T).run (secondLaw T)
    (firstLaw T).detects (secondLaw_detecting T) (firstInclude T) (coefficientProduct 8 8)
    (1 : Matrix D D ℂ) one_ne_zero X Y Z (rootValue_add _ _ _ _ _) (rootValue_add _ _ _ _ _)
    (rootValue_add _ _ _ _ _) 0 (commBudget T r hr mark U π) (multBudget T r hr mark U π)
    le_rfl (commBudget_nonneg T r hr mark U π)
    (fun a => hBound _) (fun a => hBound _) (fun a => hBound _)
    (by simp only [cornerComm, atCorner_one_eq]; exact hL)
    (by simp only [cornerComm, atCorner_one_eq]; exact hR)
    (by simp only [cornerMult, atCorner_one_eq]; exact hM)
  simpa only [cornerMult, atCorner_one_eq, mul_zero, add_zero] using hu.2.2 a b

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.full_comm_sq
#print axioms HaltingLCS.LiteralTests.full_mul_sq
