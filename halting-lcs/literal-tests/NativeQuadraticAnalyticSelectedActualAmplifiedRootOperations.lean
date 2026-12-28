import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualAmplifiedWalk
import NativeQuadraticAnalyticSelectedActualSelectedSampleResiduals
import ActualPolarCoherence
import NativeQuadraticAnalyticSelectedActualSelectedRelations

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.LiteralTests
open Filter Matrix Papers.LowTotalDegree.BCSHalting
open HaltingLCS.AuxiliaryGap HaltingLCS.ActualCornerErrors HaltingLCS.DetectingSupport
open HaltingLCSCornerBoundary BaseRestrictionGap
open scoped Matrix.Norms.Frobenius

noncomputable section
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (mark : ∀ i, Mark (T i)) (dim : ℕ → ℕ)
variable (U₀ : ∀ i, JN (T i) r hr (mark i) → U (Fin (dim i)))
variable (π : ∀ i, PairRepr (D := Fin (dim i)) (T i) r hr)
local notation "need₀" => actualAmplificationNeed T
local notation "d₀" => dimensions dim need₀
local notation "V" => actualAmplifiedAssignment T r hr mark dim need₀ U₀ π

theorem amplified_namedRoot (i : ℕ) (q : Root r hr) (a : V2 (T i)) :
    namedRoot (T i) r hr (V i) q a =
      rootValue (T i) r hr (amplifiedPi T r hr dim need₀ π i) q a :=
  decodedName_root (T i) r hr (mark i) (amplifiedU T r hr mark dim need₀ U₀ i)
    (amplifiedPi T r hr dim need₀ π i) q a

theorem amplified_namedRoot_add (i : ℕ) (q : Root r hr) (a b : V2 (T i)) :
    namedRoot (T i) r hr (V i) q (a+b) =
      namedRoot (T i) r hr (V i) q a * namedRoot (T i) r hr (V i) q b := by
  simp only [amplified_namedRoot,rootValue_add]

theorem amplified_namedRoot_zero (i : ℕ) (q : Root r hr) :
    namedRoot (T i) r hr (V i) q 0 = 1 := by
  simp only [amplified_namedRoot,rootValue_zero]

theorem amplified_relName_add (i : ℕ) (a b : Rel (T i)) :
    V i (relationName (T i) r hr (a+b)) = V i (relationName (T i) r hr a) * V i (relationName (T i) r hr b) := by
  change namedRoot (T i) r hr (V i) (relPair r hr) (relInclude (T i) (a+b)) = _
  rw [map_add]
  exact amplified_namedRoot_add T r hr mark dim U₀ π i _ _ _

/-- Roots outside the length-sixteen coefficient set are interpreted
as the identity; they cannot create new corner-boundary obligations. -/
theorem amplified_all_boundary (i : ℕ) (q : Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℂ)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hroot : ∀ p a, boundary q ‖q‖ (namedRoot (T i) r hr (V i) p a) ≤ α)
    (hbin : ∀ g, boundary q ‖q‖ (V i (.binary g)) ≤ β)
    (a : Names (T i) r hr) : boundary q ‖q‖ (V i a) ≤ α+β := by
  classical
  cases a with
  | binary g => exact (hbin g).trans (by linarith)
  | root j k hjk c =>
    by_cases hc : c ∈ V2 (T i)
    · exact (hroot ⟨(j,k),hjk⟩ ⟨c,hc⟩).trans (by linarith)
    · simp only [actualAmplifiedAssignment,decodedName,NativeQuadraticAnalytic.decodedName,dite_eq_right hc]
      simp only [boundary,OneMemClass.coe_one,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero,zero_div]
      positivity

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.amplified_namedRoot_add
#print axioms HaltingLCS.QuadraticSelected.amplified_relName_add
#print axioms HaltingLCS.QuadraticSelected.amplified_all_boundary
