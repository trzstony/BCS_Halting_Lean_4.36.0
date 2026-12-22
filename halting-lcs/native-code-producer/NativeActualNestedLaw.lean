import NativeKernelCanonicalLaw

/-! Instantiate both arithmetic kernel levels of the emitted short table.
The inner check matrix and width are read from the actual outer record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

namespace HaltingLCS.NativeActualNestedLaw

open Papers.LowTotalDegree.BCSHalting CVY
open HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeKernelCanonicalTable HaltingLCS.NativeKernelOrderedDraws
open HaltingLCS.NativeKernelCanonicalLaw (nth_mass short_expect)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeKernelShortOrdinals (shortAt)
open HaltingLCSCodeView (flatLaw)
open HaltingLCS.NativeNestedOccurrenceLaw (expect mass)
open HaltingLCS.NativeKernelNestedViews (inputFor shortTable)
open HaltingLCS.NativeNestedKernelInput (innerData)

noncomputable section

private theorem uniform_mass (w : ℕ) [Nonempty (Fin w)] (j : Fin w) :
    NativeKernelRealDrawLaw.value ((1,w) : Fraction) = ((bitUniform (Fin w)) j).toReal := by
  rw [bitUniform_apply, Fintype.card_fin]
  simp [NativeKernelRealDrawLaw.value, ENNReal.toReal_inv]

abbrev arity (v : CoefficientView) := v.2.2.1.length

def innerAt (v : CoefficientView) (S : Selected (arity v))
    (j : Fin (layerCount (arity v))) : CoefficientView :=
  nth S (innerData v).2.2.1 v.1 (fun _ => (1,arity v)) j

def innerLaw (v : CoefficientView) (S : Selected (arity v)) (hv : 0 < arity v) :
    PMF (Fin (layerCount (arity v))) :=
  letI : Nonempty (Fin (arity v)) := ⟨⟨0,hv⟩⟩
  indexedLaw S (bitUniform (Fin (arity v)))

theorem inner_table (v : CoefficientView) (S : Selected (arity v)) :
    NativeKernelViews.table (inputFor v) = List.ofFn (innerAt v S) := by
  change NativeKernelViews.table ((v.1,arity v,(innerData v).2.2.1),
    NativeKernelNestedViews.uniform (arity v)) = _
  rw [uniform_eq]
  exact exactTable S _ _ _

theorem inner_mass (v : CoefficientView) (S : Selected (arity v)) (hv : 0 < arity v)
    (j : Fin (layerCount (arity v))) :
    mass (innerAt v S j) = (innerLaw v S hv j).toReal := by
  let _ : Nonempty (Fin (arity v)) := ⟨⟨0,hv⟩⟩
  unfold innerAt innerLaw
  exact nth_mass S _ _ _ _ (uniform_mass _) j

variable {n : ℕ} (S : Selected n) (rows : List NativeCoefficientRows.Row)
variable (budget : ℕ) (μs : Fin n → Fraction)
local notation "outer" => nth S rows budget μs

theorem actual_short_expect (μ : PMF (Fin n))
    (hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (S' : ∀ i, Selected (arity (outer i))) (f : CoefficientView → ℝ) :
    expect (shortTable (n,NativeKernelViews.table ((budget,n,rows),List.ofFn μs))) f =
      bitRealExpect
        (flatLaw (indexedLaw S μ) (fun i => innerLaw (outer i) (S' i) (nth_size S rows budget μs i)))
        (f ∘ shortAt (n := n) outer (fun i => innerAt (outer i) (S' i))) := by
  rw [exactTable S rows budget μs]
  exact short_expect outer (fun i => innerAt (outer i) (S' i))
    (indexedLaw S μ) (fun i => innerLaw (outer i) (S' i) (nth_size S rows budget μs i))
    (fun i => inner_table (outer i) (S' i)) (nth_mass S rows budget μs μ hμ)
    (fun i => inner_mass (outer i) (S' i) (nth_size S rows budget μs i)) f

end
end HaltingLCS.NativeActualNestedLaw

#print axioms HaltingLCS.NativeActualNestedLaw.inner_table
#print axioms HaltingLCS.NativeActualNestedLaw.inner_mass
#print axioms HaltingLCS.NativeActualNestedLaw.actual_short_expect
