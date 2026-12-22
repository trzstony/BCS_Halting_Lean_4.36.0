import GadgetDirect
import GadgetProbability
import NativeOrderedEmitter

/-! The new weighted gadget list feeds the same exact previously checked
numeric serializer, with no further black-box compiler hypothesis. -/
set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeOrderedEmitter
open HaltingLCS.NativeRowSyntax
open HaltingLCS.NativeEmitterPrimitives

def compileFinal (L k : ℕ) (x : SignedInput) : List FinalWord :=
  orderedWeightedEmit k (compileSignedDirect L x)

theorem compileFinal_polytime (L k : ℕ) :
    ComputableInPolyTime (compileFinal L k) encSignedInput
      (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  (orderedWeightedEmit_polytime k).comp (compileSignedDirect_polytime L)

theorem compileFinal_exact (L k : ℕ) (x : SignedInput)
    (h : ∀ y ∈ x.1, 2 * y.1.length ≤ L) (hs : 4 * x.2.length + 3 ≤ L)
    (hv : ∀ y ∈ x.1, ValidMass y.2) :
    compileFinal L k x =
      (HaltingLCS.SortedBaseRows.orderedEmit
        (HaltingLCS.ExplicitCompiler.uniformize (originalWeightedRows (compileSigned L x))).toArray k).map
        encodeFinal := by
  unfold compileFinal
  rw [compileSignedDirect_eq]
  exact orderedWeightedEmit_exact k (compileSigned L x) (compileSigned_valid L x h hs hv)

end HaltingLCS.NativeLocalTemplates
