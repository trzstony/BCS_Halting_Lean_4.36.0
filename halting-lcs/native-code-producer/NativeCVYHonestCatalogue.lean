import NativeCVYHonestDrawCatalogue
import NativeHonestDualCatalogue

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 460000
set_option maxRecDepth 2000

namespace HaltingLCS.NativeCVYHonestCatalogue

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeCVYHonestAnswers HaltingLCS.NativeCVYHonestState
open HaltingLCS.NativeCVYPackets HaltingLCS.NativeCVYExposureGeometry
open HaltingLCS.NativeCVYDrawOccurrences (encOuter)
open HaltingLCS.NativeHonestDualCatalogue
open HaltingLCS.NativeNestedHonestTable
open HaltingLCS.NativeKernelHonestTable (Raw encRaw)
open HaltingLCS.NativeLegalViewPackets (CoefficientView encCoefficientView)
open NativeKernelPaddedInterpolation (Word Words encWords)

open HaltingLCS.NativeCVYDrawOccurrences (Occurrence encOccurrence)
open HaltingLCS.NativeCVYInventory (maskBudget maskBudget_polytime)

/-- The exact Fourier-facing catalogue package. The public coefficient
rank is the size of the chosen basis, not the dense assignment width. -/
def emitCatalogue (p : Build) : NativeCodeScopedTags.Catalogue × NativeCodeExtras.Input :=
  NativeHonestDualCatalogue.produce (p.1.1.length,fromDraws p)

attribute [local irreducible] NativeHonestDualCatalogue.produce

theorem emitCatalogue_polytime : ComputableInPolyTime emitCatalogue encBuild
    (encPair NativeCodeScopedTags.encCatalogue NativeCodeExtras.encInput) := by
  have h := fst encBasisData (encPair encUnary (encList encOccurrence))
  exact NativeHonestDualCatalogue.produce_polytime.comp
    (((length_list encRaw).comp h.fst').prod fromDraws_polytime)

end HaltingLCS.NativeCVYHonestCatalogue

#print axioms HaltingLCS.NativeCVYHonestCatalogue.emitCatalogue_polytime
