import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedMarker
import Mathlib.Tactic

/-! Direct small-error contradiction for assignments already reflections.
The old strategy rounding factor does not appear. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRevisionOperator
open Papers.LowTotalDegree.BCSHalting SlofstraSixRows BaseRestrictionGap
open HaltingLCSWeightedMarker

theorem gap_from_certificate {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (w a j t : U d) (δ mean C E : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hm : 0 ≤ mean) (hMean : 1/2 ≤ hsDistance w 1 → δ ≤ mean)
    (hCert : mean + hsDistance j (w*a*w⁻¹*a⁻¹)^2 +
      hsDistance (t*j*t⁻¹) (-j)^2 ≤ C*E) :
    min (δ/2) (1/16) / C < E := by
  apply lt_of_not_ge
  intro hsmall
  apply contradict_small_combined_error w a j t δ mean hδ hm hMean
  exact hCert.trans (by
    rw [mul_comm C]
    exact (le_div_iff₀ hC).mp hsmall)

end HaltingLCS.NativeRevisionOperator
#print axioms HaltingLCS.NativeRevisionOperator.gap_from_certificate
