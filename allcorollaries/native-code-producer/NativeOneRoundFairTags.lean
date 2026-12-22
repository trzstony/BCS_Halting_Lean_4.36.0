import NativeMIPVerifierTable
import NativeMIPFairScoreBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeMIPFairGame
open Matrix MIPRE NativeMIPVerifierCode
open scoped BigOperators Kronecker
noncomputable section

theorem nAnswer_eq (V : Verifier) (w : Input) : nAnswer V w = answerCount V w := by
  have h : 0 < answerCount V w := by unfold answerCount; positivity
  change answerCount V w - 1 + 1 = answerCount V w
  omega

def aliceTag (V : Verifier) (w : Input) (i : seedType V w) : Fin (nQuestion V w) :=
  ⟨xTag (V.alice (w,i.val)),(branch_valid V w i.val i.isLt).1⟩
def bobTag (V : Verifier) (w : Input) (i : seedType V w) : Fin (nQuestion V w) :=
  ⟨yTag (V.bob (w,i.val)),(branch_valid V w i.val i.isLt).2⟩

end
end HaltingLCS.NativeMIPFairGame
