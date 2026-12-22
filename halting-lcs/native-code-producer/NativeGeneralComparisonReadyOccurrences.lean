import NativeGeneralComparisonCatalogueAndMasks
import NativeCompleteHonestCatalogue

/-! The exact occurrence ordinals and normalized masses of the emitted
catalogue and Fourier table. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
set_option profiler true

namespace HaltingLCS.NativeGeneralComparison

open NativeCompleteHonestCatalogue (Ready questions emit)
open NativeHonestDualCatalogue (catalogue_lengths)
open NativeCodeFourierTickets (Packet Ticket forTable)
open NativeCVYOccurrenceLaw (mass)
open NativeCodeScopedTags (identify)

noncomputable section

theorem readyCatalogueLengths (x : Ready) : (emit x).2.2.length = (emit x).1.length :=
  (catalogue_lengths (x.1.1.length,questions x)).symm

def readyActiveOrdinal (x : Ready) (tag : NativeCodeFourierWords.Name)
    (present : tag ∈ (emit x).1) : Fin (emit x).2.2.length :=
  (activeOrdinal (emit x).1 (List.mem_iff_get.mp present).choose tag).cast
    (readyCatalogueLengths x).symm

theorem readyActiveOrdinal_raw (x : Ready) (tag : NativeCodeFourierWords.Name)
    (present : tag ∈ (emit x).1) :
    NativeCodeExtras.original (readyActiveOrdinal x tag present).val = identify ((emit x).1,tag) :=
  congrArg NativeCodeExtras.original (activeOrdinal_val (emit x).1
    (List.mem_iff_get.mp present).choose tag present)

/-- Decode each Fourier ticket into the emitted catalogue ordinals.
The fallback is irrelevant on covered words, but retains the same
default index as the concrete model constructor. -/
def readyOccurrenceWord (x : Ready) (ps : List Packet) (d : Fin (emit x).1.length)
    (i : Fin (forTable ps).length) :=
  codeOrdinalWord (emit x).1 (emit x).2 (readyCatalogueLengths x) d ((forTable ps).get i).1

theorem readyOccurrenceWord_raw (x : Ready) (ps : List Packet) (d : Fin (emit x).1.length)
    (i : Fin (forTable ps).length) (h : ∀ a ∈ ((forTable ps).get i).1, a.1 ∈ (emit x).1) :
    renameWord (fun j : Fin (emit x).2.2.length => NativeCodeExtras.original j.val)
      (readyOccurrenceWord x ps d i) = NativeCodeScopedTags.identifyWord ((emit x).1,((forTable ps).get i).1) :=
  codeOrdinalWord_identify (emit x).1 (emit x).2 (readyCatalogueLengths x) d _ h

theorem ticketLaw_emitted_mass (ls : List Ticket)
    (hTotal : (ls.map (fun a => mass a.2)).sum = 1) (i : Fin ls.length) :
    (ticketLaw ls hTotal i).toReal = mass (ls.get i).2 := by
  rw [ticketLaw, NativeOccurrenceMeasure.emitLaw, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (ticket_mass_nonneg (ls.get i))]

theorem readyTicketLaw_mass (ps : List Packet)
    (hTotal : ((forTable ps).map (fun a => mass a.2)).sum = 1)
    (i : Fin (forTable ps).length) :
    (ticketLaw (forTable ps) hTotal i).toReal = mass ((forTable ps).get i).2 :=
  ticketLaw_emitted_mass (forTable ps) hTotal i

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.readyCatalogueLengths
#print axioms HaltingLCS.NativeGeneralComparison.readyActiveOrdinal_raw
#print axioms HaltingLCS.NativeGeneralComparison.readyOccurrenceWord_raw
#print axioms HaltingLCS.NativeGeneralComparison.readyTicketLaw_mass
