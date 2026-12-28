import NativeRevisionOperatorMetric
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedRounding

/-! Exact local row identity for the actual existing row-relator definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows BaseRestrictionGap BaseWeightedRelators
open HaltingLCSWeightedRounding HaltingConjugacyWords
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {d V : Type} [Fintype d] [DecidableEq d]

private theorem pairDefect (A B : U d) (ha : A*A=1) (hb : B*B=1) :
    hsDistance (A * (B * (A * B))) 1 = hsDistance (A*B) (B*A) := by
  rw [← hsDistance_right (B*A) (A * (B * (A * B))) 1]
  have h : A * (B * (A * B)) * (B*A) = A*B := by
    calc
      _ = A * (B * (A * ((B*B)*A))) := by simp only [mul_assoc]
      _ = A * B := by rw [hb, one_mul, ha, mul_one]
  rw [h, one_mul]

theorem rowRelators_eq_defect (Z : V → U d) (hZ : ∀ v, Z v * Z v = 1)
    (v : Fin 3 → V) (b : Bool) :
    (∑ r : Fin 4, hsDistance (rowRelator Z v b r) 1 ^ 2) = rowDefect Z v b := by
  have h0 : hsDistance (rowRelator Z v b 0) 1 =
      hsDistance (Z (v 0) * Z (v 1) * Z (v 2)) (signedUnitary d b) := by
    change hsDistance ((Z (v 0) * (Z (v 1) * (Z (v 2) * 1))) *
        signedUnitary d b) 1 = _
    rw [mul_one, ← mul_assoc (Z (v 0)), ← hsDistance_right (signedUnitary d b)
      (Z (v 0) * Z (v 1) * Z (v 2)) (signedUnitary d b), signedUnitary_mul_self]
  have h1 : hsDistance (rowRelator Z v b 1) 1 =
      hsDistance (Z (v 0) * Z (v 1)) (Z (v 1) * Z (v 0)) := by
    change hsDistance ((Z (v 0) * (Z (v 1) * (Z (v 0) * (Z (v 1) * 1)))) * 1) 1 = _
    simp only [mul_one]
    exact pairDefect _ _ (hZ _) (hZ _)
  have h2 : hsDistance (rowRelator Z v b 2) 1 =
      hsDistance (Z (v 0) * Z (v 2)) (Z (v 2) * Z (v 0)) := by
    change hsDistance ((Z (v 0) * (Z (v 2) * (Z (v 0) * (Z (v 2) * 1)))) * 1) 1 = _
    simp only [mul_one]
    exact pairDefect _ _ (hZ _) (hZ _)
  have h3 : hsDistance (rowRelator Z v b 3) 1 =
      hsDistance (Z (v 1) * Z (v 2)) (Z (v 2) * Z (v 1)) := by
    change hsDistance ((Z (v 1) * (Z (v 2) * (Z (v 1) * (Z (v 2) * 1)))) * 1) 1 = _
    simp only [mul_one]
    exact pairDefect _ _ (hZ _) (hZ _)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change hsDistance (rowRelator Z v b 0) 1 ^ 2 +
    (hsDistance (rowRelator Z v b 1) 1 ^ 2 +
    (hsDistance (rowRelator Z v b 2) 1 ^ 2 +
    (hsDistance (rowRelator Z v b 3) 1 ^ 2 + 0))) = _
  rw [h0,h1,h2,h3]
  unfold rowDefect
  simp only [signedUnitary]
  ring


end
end HaltingLCS.NativeRevisionOperator
#print axioms HaltingLCS.NativeRevisionOperator.rowRelators_eq_defect
