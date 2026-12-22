import NativeFreshRegisterHeterogeneous
import NativeFreshRegisterUnitaryFinOne
import NativeSequentialRankOne

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeFreshRegister
open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open scoped BigOperators ComplexOrder

/-- The unitary path model itself is a legal ordinary instrument strategy:
one private label suffices, the shared density is a normalized rank-one
matrix, and the visible outcomes are the original modulo projectors. -/
theorem physical_to_instrumentWinAbove (V : Verifier) (hw : V.WellFormed) (t : ℝ) (w : Input) :
    physicalWinAbove V t w → InstrumentWinAbove V hw t w := by
  rintro ⟨d,hd,U,hU,v,hv,ht⟩
  have ha : 0 < V.answerCount w := by unfold Verifier.answerCount; positivity
  let K := unitaryInstrumentFinOne V w d U
  let ρ := rankOneDensity v
  refine ⟨fun _ => d,1,(⟨0,ha⟩,0),fun _ => K,ρ,
    rankOneDensity_pos v hv,rankOneDensity_trace v hv,
    fun _ h => unitaryInstrumentFinOne_complete V w d U hU h,?_⟩
  change t < heteroInstrumentMixedScore V w hw (D := fun _ => Fin d)
    (fun _ => K) (rankOneDensity v)
  rw [heteroInstrumentMixedScore_const,instrumentMixedScore,rankOne_score]
  change t < accumulatedEnergy (instrumentBranches V w hw K) v / energy v
  rw [instrumentBranches_energy,unitaryInstrumentFinOne_score]
  exact ht

theorem instrumentWinAbove_iff_physical (V : Verifier) (hw : V.WellFormed) (t : ℝ) (w : Input) :
    InstrumentWinAbove V hw t w ↔ physicalWinAbove V t w :=
  ⟨instrumentWinAbove_to_physical V hw t w,physical_to_instrumentWinAbove V hw t w⟩

theorem instrumentWinAbove_re (V : Verifier) (hw : V.WellFormed) (p q : ℕ) (hq : 0 < q) :
    REPred (InstrumentWinAbove V hw ((p : ℝ)/q)) := by
  exact (physicalWinAbove_re V hw p q hq).of_eq
    (fun w => (instrumentWinAbove_iff_physical V hw _ w).symm)

end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.instrumentWinAbove_iff_physical
#print axioms HaltingLCS.NativeFreshRegister.instrumentWinAbove_re
