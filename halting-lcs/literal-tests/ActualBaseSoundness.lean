import ActualBaseCompleteness
import HaltingLCSLocalSoundness

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness QuantumParallelRepetition
open HaltingLCS.LocalWeighted

noncomputable section
variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

local instance : DecidableEq (BaseNames T r hr mark) := Classical.decEq _
local instance : DecidableEq (BaseRelators T r hr mark) := Classical.decEq _
local instance : Fintype (BaseRelators T r hr mark) := Fintype.ofFinite _

local instance : Nonempty (uniformRow (presentationWord T r hr mark) (actualJointMarker T r hr mark)
    (presentationWeight T r hr mark)) :=
  uniformRowNonempty _ _ _ (presentationWeight_pos T r hr mark)

def actualBaseGame := BaseGame.game (actualBaseLayout T r hr mark)

def actualMeanSeparation (δ : ℝ) : Prop :=
  MeanSeparation (presentationWord T r hr mark) (actualJointMarker T r hr mark)
    (presentationWeight T r hr mark) δ

theorem actual_presentationWord_length (a : BaseRelators T r hr mark) :
    (presentationWord T r hr mark a).length ≤ 5 := by
  rcases a with ⟨w,⟨a,rfl⟩⟩
  exact actualJointWord_length T r hr mark a

/-- The copied, exact base game inherits a gap from the literal joint
mean separation. The constant depends only on the input separation
and the fixed word-length cap 5. -/
theorem actual_base_value_gap (δ : ℝ) (hδ : 0 < δ)
    (hSep : actualMeanSeparation T r hr mark δ) :
    0 < localGap (uniformBound 5) δ / 2 ∧
      entangledValue (actualBaseGame T r hr mark) ≤ 1 - localGap (uniformBound 5) δ / 2 := by
  have h := local_uniform_soundness (presentationWord T r hr mark)
    (actualJointMarker T r hr mark) (presentationWeight T r hr mark)
    (presentationWeight_pos T r hr mark) (presentationWeight_total T r hr mark)
    δ hδ hSep 5 (actual_presentationWord_length T r hr mark)
    ((actualJointMarker_length T r hr mark).le.trans (by decide : 1 ≤ 5))
  exact ⟨div_pos h.1 (by norm_num), h.2.2⟩

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.actual_base_value_gap
