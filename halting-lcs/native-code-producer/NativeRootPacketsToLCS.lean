import NativeActualRootPackets
import GadgetCompactNames

/-! The final occurrence-preserving width-three lowering applied to the
actual emitted root-law packets. This exposes a single program on the
paired machine/input code once the two packet producers are instantiated. -/
set_option autoImplicit false
namespace HaltingLCS.NativeRootPacketsToLCS

open Turing.MultiTapeTM ComputableInPolyTime
open NativeActualRootPackets
open NativeCodeScopedTags (encName)
open HaltingLCS.NativeLocalTemplates (compileEncodedCompactFinal compileEncodedCompactFinal_polytime)

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

noncomputable def compile (L k : ℕ) (test : Test) (honest : HonestProducer) (p : RawInput) :=
  compileEncodedCompactFinal encName L k (fromPaired eq es test honest p)

theorem compile_polytime (L k : ℕ) {test : Test} {honest : HonestProducer}
    (ht : ComputableInPolyTime test NativeRootKernelChecks.encOutput
      (encList NativeCodeFourierTickets.encPacket))
    (hh : ComputableInPolyTime honest NativeRootKernelChecks.encInput NativeRootPacketWiring.encHonest) :
    ComputableInPolyTime (compile eq es L k test honest) encRaw (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  (compileEncodedCompactFinal_polytime encName L k).comp (fromPaired_polytime eq es ht hh)

end HaltingLCS.NativeRootPacketsToLCS

#print axioms HaltingLCS.NativeRootPacketsToLCS.compile_polytime
