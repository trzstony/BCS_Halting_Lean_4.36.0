import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualSecondRootUpgrade
import NativeQuadraticAnalyticSelectedActualTableSelected

set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Matrix Finset Papers.LowTotalDegree.BCSHalting
open HaltingLCS.LiteralTests HaltingLCSExtendTable HaltingLCSCornerBoundary
open BaseRestrictionGap HaltingLCSExtendSplits HaltingLCSRootWords

noncomputable section
variable (ω : Filter ℕ) (T : ℕ → Spec) (r : ℕ) (hr : 4 < r) (dim : ℕ → ℕ)
variable (Q : ∀ n, Matrix (Fin (dim n)) (Fin (dim n)) ℂ)
variable (V : ∀ n, Names (T n) r hr → U (Fin (dim n)))

def maximumBinaryLength : ℕ := (Finset.univ : Finset (Table r)).sup (fun g => (binaryWord r hr g).length)

theorem binaryLength_le (g : Table r) : (binaryWord r hr g).length ≤ maximumBinaryLength r hr :=
  Finset.le_sup (f := fun g => (binaryWord r hr g).length) (Finset.mem_univ g)

def binaryBoundaryBudget (l : ℕ) (α m : ℝ) : ℝ :=
  Real.sqrt (2 * ((l : ℝ) * selectedTableBeta α m) ^ 2 +
    4 * ((l : ℝ) * Real.sqrt m + Real.sqrt m) ^ 2)

theorem binaryBudget_nonneg (l : ℕ) (α m : ℝ) : 0 ≤ binaryBoundaryBudget l α m :=
  Real.sqrt_nonneg _

theorem binaryBudget_tendsto (l : ℕ) (α m : ℕ → ℝ)
    (hα : Tendsto α ω (𝓝 0)) (hm : Tendsto m ω (𝓝 0)) :
    Tendsto (fun i => binaryBoundaryBudget l (α i) (m i)) ω (𝓝 0) := by
  have hB := (((hα.pow 2).const_mul 2).add (hm.const_mul 4)).sqrt
  have hL := ((hB.const_mul (l : ℝ)).pow 2).const_mul 2
  have hR := ((((hm.sqrt.const_mul (l : ℝ)).add hm.sqrt).pow 2).const_mul 4)
  simpa only [binaryBoundaryBudget, selectedTableBeta, zero_pow (by decide : 2 ≠ 0),
    Real.sqrt_zero, mul_zero, add_zero] using (hL.add hR).sqrt

theorem binary_all_boundary (i : ℕ) (hne : Q i ≠ 0) (hQ : (Q i).IsHermitian)
    (hQQ : Q i * Q i = Q i) (α : ℝ) (hα : 0 ≤ α)
    (hE : ∀ p : TopPair r, boundary (Q i) ‖Q i‖
      (V i (.root (.inl p.val.1) (.inl p.val.2) (topAllowed p.property) 1)) ≤ α)
    (g : Table r) :
    boundary (Q i) ‖Q i‖ (V i (.binary g)) ≤
      binaryBoundaryBudget (maximumBinaryLength r hr) α (tableCornerBudget (T i) r hr (V i) (Q i)) := by
  let μ := tableCornerBudget (T i) r hr (V i) (Q i)
  let L := maximumBinaryLength r hr
  have hn : 0 ≤ ((binaryWord r hr g).length : ℝ) := by positivity
  have hl : ((binaryWord r hr g).length : ℝ) ≤ (L : ℝ) := by exact_mod_cast binaryLength_le r hr g
  have hB := selectedTable_boundary_sq (T i) r hr (V i) (Q i) hne hQ hQQ α hα hE g
  have hL := pow_le_pow_left₀
    (mul_nonneg hn (Real.sqrt_nonneg (2*α^2+4*μ)))
    (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (2*α^2+4*μ))) 2
  have hR := pow_le_pow_left₀
    (add_nonneg (mul_nonneg hn (Real.sqrt_nonneg μ)) (Real.sqrt_nonneg μ))
    (add_le_add (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg μ)) le_rfl) 2
  unfold binaryBoundaryBudget
  apply (Real.le_sqrt (boundary_nonneg (Q i) (norm_nonneg _) _) (by positivity)).mpr
  exact hB.trans (add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
    (mul_le_mul_of_nonneg_left hR (by norm_num)))

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.binaryBudget_tendsto
#print axioms HaltingLCS.QuadraticSelected.binary_all_boundary
