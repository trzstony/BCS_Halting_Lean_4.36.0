import NativeLegalViewPackets
import NativeCVYOccurrenceLaw
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewCompose

/-! Convert an ordinal-exact short table and its exact pointwise product
masses to the nested sampler law, retaining repeated legal views. -/
set_option autoImplicit false
set_option maxHeartbeats 350000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCSCodeView (flatLaw expect_flatLaw)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeLegalViewPackets (CoefficientView)
open scoped BigOperators

noncomputable section

theorem shortViews_expectation {R : Type} [Fintype R] {Q : R → Type} [∀ r, Fintype (Q r)]
    {N : ℕ} (e : Fin N ≃ Σ r, Q r) (p : PMF R) (q : ∀ r, PMF (Q r))
    (v : (Σ r, Q r) → CoefficientView) (vs : List CoefficientView)
    (hList : vs = List.ofFn (v ∘ e))
    (hMass : ∀ a, mass (v a).2.2.2.2 = (p a.1).toReal * (q a.1 a.2).toReal)
    (f : CoefficientView → ℝ) :
    expectation (vs.map (fun t => (t,t.2.2.2.2))) f =
      bitRealExpect (flatLaw p q) (f ∘ v) := by
  rw [hList,expect_flatLaw]
  simp only [expectation,List.map_ofFn,Function.comp_def,List.sum_ofFn,hMass]
  trans ∑ a : (Σ r, Q r), ((p a.1).toReal * (q a.1 a.2).toReal) * f (v a)
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · rw [Fintype.sum_sigma]
    unfold bitRealExpect
    simp only [mul_assoc,Finset.mul_sum]

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.shortViews_expectation
