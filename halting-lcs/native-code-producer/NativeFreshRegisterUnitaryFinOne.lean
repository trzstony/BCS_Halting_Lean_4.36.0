import NativeFreshRegisterAcceptedScore
import NativeFreshRegisterUnitaryFinOneCore

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeFreshRegister
open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

theorem unitaryInstrumentFinOne_score (V : Verifier) (w : Input) (hw : V.WellFormed) (d : ℕ)
    (U : Gates d) (v : Basis V w d → ℂ) :
    instrumentScore V w hw (unitaryInstrumentFinOne V w d U) v = physicalScore V w d U v := by
  unfold instrumentScore physicalScore pathScore
  congr 1
  rw [← List.attach_map_val (l := V.acceptedPaths w),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  rw [refinements_finOne,Finset.sum_singleton,unitaryInstrumentFinOne_path]
  rw [(taggedAccepted_spec (d := Fin d) (E := Fin 1) V w hw l).1]
  rfl

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.unitaryInstrumentFinOne_score
