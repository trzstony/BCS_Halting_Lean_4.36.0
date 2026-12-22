import NativeReadyFourierOccurrences

set_option autoImplicit false
namespace HaltingLCS.NativeReadyFourierOccurrences

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeCompleteHonestCatalogue (Ready emit)
open NativeGeneralComparison (Cover readyOccurrenceWord ticketLaw)
open NativeCodeFourierTickets (Packet forTable)
open NativeCVYOccurrenceLaw (mass)
open NativeActualPairedRootCode (packetLabels)

noncomputable section
variable (s : NativeCodeScopedTags.ScopeData) (x : Ready) (ps : List Packet)
variable (d : Fin (emit x).1.length)
variable (hE : Nonempty (ExtraIndex (packetLabels (packet s x ps))))
variable (hCover : ∀ p ∈ ps, Cover x p)
variable (hPos : ∀ p ∈ ps, 0 < NativeRootMassArithmetic.value p.2.2.2)
variable (hTotal : ((forTable ps).map (fun p => mass p.2)).sum = 1)

theorem completed_eq :
    let _ : Nonempty (ExtraIndex (NativeCodeExtras.labels (emit x).2)) := hE
    (occurrences s x ps d hE hCover hPos hTotal).completed (packet s x ps) =
      completedLaw (NativeCodeExtras.labels (emit x).2)
        ((ticketLaw (forTable ps) hTotal).map (readyOccurrenceWord x ps d)) :=
  rfl

end
end HaltingLCS.NativeReadyFourierOccurrences

#print axioms HaltingLCS.NativeReadyFourierOccurrences.completed_eq
