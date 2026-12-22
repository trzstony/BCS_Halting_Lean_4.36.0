import NativeCompleteHonestCatalogue
import NativeGeneralComparisonRecordedRows
import NativeKernelNestedViews

/-! The recorded ambient basis has exactly the emitted dense name count
and the original codeword at every designated input name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeActualHonestRows

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeView
open HaltingLCS.NativeLegalViewPackets (CoefficientView)
open HaltingLCS.NativeKernelHonestTable (Raw suffixCount suffixCount_exact)
open HaltingLCS.NativeNestedHonestTable
open HaltingLCS.NativeKernelNestedViews (globalCount auxWidth)
open HaltingLCS.NativeBinarySelection (rowVec bitValue)

noncomputable section

theorem suffix_exact (n : ℕ) : suffixCount n = auxWidth n := by
  rw [suffixCount_exact,NativeKernelNestedViews.auxWidth]
  rw [← pow_succ,← pow_mul]
  rfl

theorem widths_exact (vs : List CoefficientView) :
    NativeNestedHonestTable.widths (vs.map NativeNestedKernelInput.innerData) =
      NativeKernelNestedViews.widths vs := by
  simp only [NativeNestedHonestTable.widths, NativeKernelNestedViews.widths,
    List.map_map, suffix_exact]
  rfl

theorem honestRow_length (b : Raw) (vs : List CoefficientView) :
    (fromCoefficientViews (b,vs)).length = NativeKernelNestedViews.denseNameCount (b.1,vs) := by
  unfold fromCoefficientViews
  rw [table_length]
  simp only [orderedInput, nOuter, suffix_exact, widths_exact,
    NativeKernelNestedViews.denseNameCount, NativeKernelNestedViews.globalCount]

theorem honestRow_input (b : Raw) (vs : List CoefficientView) (j : Fin b.1) :
    (fromCoefficientViews (b,vs)).getD j.val false = b.2.2.getD j.val false :=
  table_get_input (orderedInput (b,vs)) j.val j.isLt

end
end HaltingLCS.NativeActualHonestRows

#print axioms HaltingLCS.NativeActualHonestRows.honestRow_length
#print axioms HaltingLCS.NativeActualHonestRows.honestRow_input
