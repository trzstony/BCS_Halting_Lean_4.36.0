import NativeActualPairedRootCode
import NativeCompleteCatalogueWidths
import NativeGeneralComparisonReadyOccurrences
import NativeGeneralComparisonRuntimeCoverage

/-! The exact Fourier occurrence object for any fully covered emitted
catalogue. Use the same ordinal PMF as the actual model constructor. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace HaltingLCS.NativeReadyFourierOccurrences

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeCompleteHonestCatalogue (Ready emit ready_label_widths)
open NativeGeneralComparison (Cover forTable_word_support readyOccurrenceWord
  readyOccurrenceWord_raw readyTicketLaw_mass)
open NativeCodeFourierTickets (Packet forTable)
open NativeCodeJoinedEmitter (RootPacket)
open NativeCVYOccurrenceLaw (mass)
open NativeActualPairedRootCode (FourierOccurrences rawCodeWord packetLabels extraInput)

noncomputable section

variable (s : NativeCodeScopedTags.ScopeData) -- scoped marker and public origins
variable (x : Ready) (ps : List Packet)

def packet : RootPacket := (s,(emit x).1,(emit x).2,ps)

def occurrences (d : Fin (emit x).1.length)
    (hE : Nonempty (ExtraIndex (packetLabels (packet s x ps))))
    (hCover : ∀ p ∈ ps, Cover x p)
    (hPositive : ∀ p ∈ ps, 0 < NativeRootMassArithmetic.value p.2.2.2)
    (hTotal : ((forTable ps).map (fun t => mass t.2)).sum = 1) :
    FourierOccurrences (packet s x ps) where
  widths := ready_label_widths x
  extra_nonempty := hE
  admitted := fun p hp => (hCover p hp).1
  positive := hPositive
  law := NativeGeneralComparison.ticketLaw (forTable ps) hTotal
  word := readyOccurrenceWord x ps d
  mass_at i := by
    refine (readyTicketLaw_mass ps hTotal i).trans ?_
    change mass ((forTable ps).get i).2 =
      (NativeRootMassArithmetic.value ((forTable ps).get i).2 : ℝ)
    simp only [mass, NativeRootMassArithmetic.value, Rat.cast_div, Rat.cast_natCast]
  identify_at i := by
    have h := readyOccurrenceWord_raw x ps d i
      (forTable_word_support (emit x).1 ps hCover _ (List.get_mem _ i))
    refine h.symm.trans ?_
    let w := readyOccurrenceWord x ps d i
    change w.map (fun a => (NativeCodeExtras.original a.1.val,a.2)) =
      (w.map (fun a => (Generator.original a.1,a.2))).map
        (Prod.map (NativeCodeExtras.genOf (emit x).2) id)
    simp only [List.map_map]
    rfl

end
end HaltingLCS.NativeReadyFourierOccurrences

#print axioms HaltingLCS.NativeReadyFourierOccurrences.occurrences
