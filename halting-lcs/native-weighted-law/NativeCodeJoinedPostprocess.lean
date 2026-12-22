import NativeCodeJoinedEmitter

namespace HaltingLCS.NativeCodeJoinedEmitter

open Turing.MultiTapeTM ComputableInPolyTime

theorem withFinalEmitter_polytime {nq ns : ℕ} {Y : Type}
    (eq : HaltingLCS.BinaryPairedPrefix.States ≃ Fin nq)
    (es : HaltingLCS.BinaryUniversalPrefix.Tape ≃ Fin ns)
    (eY : Y ↪ List Bool) (emit : Output → Y) (h : ComputableInPolyTime emit encOutput eY) :
    ComputableInPolyTime (fun p => emit (pairedWithSuppliedCode eq es p)) encPairedInput eY :=
  h.comp (pairedWithSuppliedCode_polytime eq es)

end HaltingLCS.NativeCodeJoinedEmitter

#print axioms HaltingLCS.NativeCodeJoinedEmitter.withFinalEmitter_polytime
