import NativeRootPacketsToLCS
import NativeKernelCompletePacketRuntime
import NativeCompleteHonestCatalogue

/-! Native executable reduction candidate with no supplied root packet
table. Its polynomial-time certification is separate from proving
its exact completeness and 0.9135 soundness. -/
set_option autoImplicit false
namespace HaltingLCS.NativeHaltingLCSRuntime

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeRootPacketsToLCS
open HaltingLCS.NativeActualRootPackets (RawInput encRaw)

variable {nq ns : ℕ}
variable (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
variable (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)

noncomputable def compiler (L k : ℕ) (p : RawInput) :=
  compile eq es L k NativeKernelCompletePacketRuntime.packets NativeCompleteHonestCatalogue.catalogue p

theorem compiler_polytime (L k : ℕ) :
    ComputableInPolyTime (compiler eq es L k) encRaw (encList HaltingLCS.NativeRowEmitter.finalEncoding) :=
  compile_polytime eq es L k NativeKernelCompletePacketRuntime.packets_polytime
    NativeCompleteHonestCatalogue.catalogue_polytime

end HaltingLCS.NativeHaltingLCSRuntime

#print axioms HaltingLCS.NativeHaltingLCSRuntime.compiler_polytime
