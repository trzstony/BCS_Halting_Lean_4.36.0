import NativeKernelPacketTable
import NativeCVYOccurrenceLaw
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeViewModel
import NativeOrderedViewFidelity

/-! The actual CVY location mixture samples input names and all ordered
nested-view slots at their respective exact masses. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCSCodeView (Views mixedLaw expect_mixedLaw expect_slotLaw)
open HaltingLCS.NativeKernelPacketTable (Input cvyMasses massInputs)
open HaltingLCS.NativeCVYOccurrenceLaw (expectation mass)
open HaltingLCS.NativeViewSlotLaw (BitTicket ViewTicket Fraction halfInput halfSlots mixture)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeOrderedViewFidelity (Witness)
open scoped BigOperators

noncomputable section

private theorem real_halves_input (u : List BitTicket) (f : ℕ → ℝ) :
    expectation (u.map halfInput) f = expectation u f / 2 := by
  have h (t : BitTicket) : mass (halfInput t).2 * f (halfInput t).1 =
      (1/2 : ℝ) * (mass t.2 * f t.1) := by
    simp only [halfInput,mass,Nat.cast_mul,Nat.cast_ofNat,div_div]
    ring
  simp only [expectation,List.map_map,Function.comp_def,h,List.sum_map_mul_left]
  ring

private theorem real_halfSlots (v : ViewTicket) (f : ℕ → ℝ) :
    expectation (halfSlots v) f = mass v.2 *
      (𝔼 j : Fin v.1.length, f (v.1.get j)) / 2 := by
  have hm : mass (v.2.1,2*v.1.length*v.2.2) = mass v.2 / v.1.length / 2 := by
    simp only [mass,Nat.cast_mul,Nat.cast_ofNat,div_div]
    congr 1
    ring
  simp only [expectation,halfSlots,List.map_map,Function.comp_def,hm,List.sum_map_mul_left,
    Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have he : (v.1.map f).sum = ∑ j : Fin v.1.length, f (v.1.get j) := by
    rw [← List.sum_ofFn]
    change (v.1.map f).sum = (List.ofFn (f ∘ v.1.get)).sum
    rw [← List.map_ofFn,List.ofFn_get]
  rw [he]
  ring

private theorem real_flatSlots (vs : List ViewTicket) (f : ℕ → ℝ) :
    expectation (vs.flatMap halfSlots) f =
      expectation vs (fun r => 𝔼 j : Fin r.length, f (r.get j)) / 2 := by
  induction vs with
  | nil => simp [expectation]
  | cons v vs ih =>
    have hv := real_halfSlots v f
    simp only [expectation,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih hv ⊢
    rw [hv,ih]
    ring

theorem weightedNames_expectation {n l : ℕ} (us : Fin l → Fraction) (q : Fin l → Fin n)
    (μ : PMF (Fin l)) (hMass : ∀ i, mass (us i) = (μ i).toReal)
    (hName : ∀ i, (q i).val = i.val) (f : ℕ → ℝ) :
    expectation (NativeKernelDraws.weightedNames (List.ofFn us)) f =
      bitRealExpect μ (fun i => f (q i).val) := by
  have h : (List.ofFn us).zipIdx = List.ofFn (fun i => (us i,i.val)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]
  rw [NativeKernelDraws.weightedNames,h]
  simp only [expectation,List.map_ofFn,Function.comp_def,List.sum_ofFn,hMass,hName,bitRealExpect]


theorem cvyMasses_expectation {n l : ℕ} {R : Type} [Fintype R]
    (x : Input) (vs : List CoefficientView) (V : Views n R)
    (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
    (p : PMF R) (q : Fin l → Fin n) (μ : PMF (Fin l))
    (hInput : ∀ a : ℕ → ℝ, expectation (NativeKernelDraws.weightedNames x.2) a =
      bitRealExpect μ (fun i => a (q i).val))
    (hViews : ∀ a : CoefficientView → ℝ, expectation (vs.map (fun v => (v,v.2.2.2.2))) a =
      bitRealExpect p (a ∘ views))
    (f : ℕ → ℝ) :
    expectation (cvyMasses (x,vs)) f = bitRealExpect (mixedLaw V p q μ) (fun i => f i.val) := by
  have hjoin : ∀ (a b : List BitTicket), expectation (a ++ b) f =
      expectation a f + expectation b f := by intros; simp [expectation]
  simp only [cvyMasses,massInputs,mixture,hjoin,real_halves_input,real_flatSlots,hInput,
    expect_mixedLaw,expect_slotLaw,Function.comp_apply]
  have he : expectation (vs.map (fun v => (v.2.2.1,v.2.2.2.2)))
      (fun r => 𝔼 j : Fin r.length, f (r.get j)) =
      expectation (vs.map (fun v => (v,v.2.2.2.2)))
        (fun v => 𝔼 j : Fin v.2.2.1.length, f (v.2.2.1.get j)) := by
    simp only [expectation,List.map_map,Function.comp_def]
  rw [he,hViews]
  have hf : (fun r => 𝔼 j : Fin (views r).2.2.1.length, f ((views r).2.2.1.get j)) =
      (fun r => 𝔼 j : Fin (V.width r), f (V.index r j).val) := by
    funext r
    refine Fintype.expect_equiv (finCongr (w r).size_eq) _ _ ?_
    intro j
    exact congrArg f ((w r).exactIndex j)
  simp only [Function.comp_def,hf]
  ring

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.weightedNames_expectation
#print axioms HaltingLCS.NativeGeneralComparison.cvyMasses_expectation
