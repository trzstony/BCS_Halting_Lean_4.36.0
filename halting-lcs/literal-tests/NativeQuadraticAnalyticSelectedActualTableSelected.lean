import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualTableLocalize

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Matrix Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCSRootWords HaltingLCSExtendTable HaltingLCS.LiteralTests
open HaltingLCSCornerBoundary HaltingLCSExtendUniform BaseRestrictionGap

noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (T : Spec) (r : ℕ) (hr : 4 < r)
variable (V : Names T r hr → U n) (e : Matrix n n ℂ)

theorem table_side_sq_bound (p : TablePattern r) :
    atCorner e (tableDifference T r hr V p) ‖e‖ ^ 2 ≤ tableCornerBudget T r hr V e := by
  unfold tableCornerBudget
  exact Finset.single_le_sum (f := fun p : TablePattern r =>
    atCorner e (tableDifference T r hr V p) ‖e‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

theorem table_side_bound (p : TablePattern r) :
    atCorner e (tableDifference T r hr V p) ‖e‖ ≤ Real.sqrt (tableCornerBudget T r hr V e) := by
  apply (Real.le_sqrt (by unfold atCorner; positivity) (tableCornerBudget_nonneg T r hr V e)).mpr
  exact table_side_sq_bound T r hr V e p

def selectedTable (g : Table r) := V (.binary g)

theorem selectedTable_one_error :
    atCorner e ((selectedTable T r hr V 1 : M) - 1) ‖e‖ ≤ Real.sqrt (tableCornerBudget T r hr V e) := by
  have h := table_side_bound T r hr V e (.inl (1,1))
  change atCorner e (((selectedTable T r hr V 1 * selectedTable T r hr V 1 : U n) : M) -
    (selectedTable T r hr V (1*1) : M)) ‖e‖ ≤ _ at h
  rw [one_mul, Submonoid.coe_mul] at h
  have he : (selectedTable T r hr V 1 : M) * (selectedTable T r hr V 1 : M) -
      (selectedTable T r hr V 1 : M) =
      (selectedTable T r hr V 1 : M) * ((selectedTable T r hr V 1 : M)-1) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
  rw [he, atCorner_left_unitary] at h
  exact h

def selectedTableBeta (α m : ℝ) : ℝ := Real.sqrt (2*α^2+4*m)

theorem selectedTable_boundary_sq
    (hq : e ≠ 0) (hQ : e.IsHermitian) (hQQ : e*e=e)
    (α : ℝ) (_hα : 0 ≤ α)
    (hElem : ∀ p : TopPair r, boundary e ‖e‖
      (V (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1)) ≤ α)
    (g : Table r) :
    boundary e ‖e‖ (selectedTable T r hr V g) ^ 2 ≤
      2 * (((binaryWord r hr g).length : ℝ) * selectedTableBeta α (tableCornerBudget T r hr V e)) ^ 2 +
      4 * (((binaryWord r hr g).length : ℝ) * Real.sqrt (tableCornerBudget T r hr V e) +
        Real.sqrt (tableCornerBudget T r hr V e)) ^ 2 := by
  let η := Real.sqrt (tableCornerBudget T r hr V e)
  let β := selectedTableBeta α (tableCornerBudget T r hr V e)
  have hM (g h : Table r) :
      atCorner e ((selectedTable T r hr V (g*h) : M) -
        ((selectedTable T r hr V g * selectedTable T r hr V h : U n) : M)) ‖e‖ ≤ η := by
    rw [← atCorner_neg e _ ‖e‖, neg_sub]
    exact table_side_bound T r hr V e (.inl (g,h))
  have hI := selectedTable_one_error T r hr V e
  refine binary_corner_bound r hr e hq hQ hQQ (selectedTable T r hr V) η η β
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hM hI ?_ g
  intro p
  apply (Real.le_sqrt (boundary_nonneg e (norm_nonneg e) _) (by
    have h := tableCornerBudget_nonneg T r hr V e
    positivity)).mpr
  have h := boundary_squared_perturbation e hq hQ hQQ
    (V (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1))
    (V (.binary (elementaryTable r p)))
  have h1 := pow_le_pow_left₀ (boundary_nonneg e (norm_nonneg e) _) (hElem p) 2
  have h2 := table_side_sq_bound T r hr V e (.inr p)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.selectedTable_boundary_sq
