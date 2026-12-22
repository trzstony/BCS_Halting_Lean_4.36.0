import Papers.LowTotalDegree.BCSHalting.CVYBitConditionalLaw
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.List.OfFn

/-! Exact PMF conversion for an ordered array of nonnegative rational
masses. It keeps the occurrence type, even when multiple entries share
the same labels or some have zero mass. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace HaltingLCS.NativeOccurrenceMeasure

open Papers.LowTotalDegree.BCSHalting.CVY
open scoped BigOperators ENNReal
noncomputable section

variable {A : Type} (l : List A) (mass : A → ℝ)

def emitLaw (hn : ∀ x ∈ l, 0 ≤ mass x) (hs : (l.map mass).sum = 1) : PMF (Fin l.length) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (mass (l.get i))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn _ (List.get_mem ..))]
    rw [← List.sum_ofFn]
    change ENNReal.ofReal (List.ofFn (mass ∘ l.get)).sum = 1
    rw [← List.map_ofFn, List.ofFn_get, hs, ENNReal.ofReal_one])

theorem emitLaw_exact {B : Type} (name : A → B) (f : B → ℝ)
    (hn : ∀ x ∈ l, 0 ≤ mass x) (hs : (l.map mass).sum = 1) :
    bitRealExpect (emitLaw l mass hn hs) (fun i => f (name (l.get i))) =
      (l.map fun x => mass x * f (name x)).sum := by
  unfold bitRealExpect
  simp only [emitLaw,PMF.ofFintype_apply,ENNReal.toReal_ofReal (hn _ (List.get_mem ..))]
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun x => mass x * f (name x)) ∘ l.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem equal_of_equal_expectations {B : Type} [Fintype B] (p q : PMF B)
    (h : ∀ f : B → ℝ, bitRealExpect p f = bitRealExpect q f) : p = q := by
  classical
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top b) (q.apply_ne_top b)).mp
  specialize h (fun j => if j = b then 1 else 0)
  simpa only [bitRealExpect,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

end
end HaltingLCS.NativeOccurrenceMeasure

#print axioms HaltingLCS.NativeOccurrenceMeasure.emitLaw_exact
#print axioms HaltingLCS.NativeOccurrenceMeasure.equal_of_equal_expectations
