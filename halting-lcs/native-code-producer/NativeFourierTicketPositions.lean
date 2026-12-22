import NativeCodeFourierTickets
import CslibFrontier.Foundations.Data.List.FlatMapPositions

/-! Reuse CSLib Frontier's exact flattened positions for the executable
Fourier ticket list. Repeated ticket values retain distinct positions. -/
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace HaltingLCS.NativeCodeFourierTickets

variable (ps : List Packet)

abbrev PacketPosition :=
  Σ i : Fin ps.length, Fin (forPacket (ps.get i)).length

def tablePosition (a : PacketPosition ps) : Fin (forTable ps).length :=
  ⟨((ps.take a.1.val).flatMap forPacket).length + a.2.val,
    List.flatMap_prefix_add_lt ps forPacket a.1.isLt a.2.isLt⟩

theorem tablePosition_get (a : PacketPosition ps) :
    (forTable ps).get (tablePosition ps a) = (forPacket (ps.get a.1)).get a.2 :=
  List.getElem_flatMap_prefix_add ps forPacket a.1.isLt a.2.isLt

theorem tablePosition_injective : Function.Injective (tablePosition ps) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  obtain ⟨hi,hj⟩ := List.flatMap_prefix_add_injective ps forPacket
    i.isLt j.isLt k.isLt l.isLt (congrArg Fin.val h)
  have h₁ : i = k := Fin.ext hi
  subst k
  have h₂ : j = l := Fin.ext hj
  subst l
  rfl

theorem tablePosition_surjective : Function.Surjective (tablePosition ps) := by
  intro k
  obtain ⟨i,hi,j,hj,he⟩ := List.exists_flatMap_prefix_add ps forPacket k.isLt
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,Fin.ext he.symm⟩

end HaltingLCS.NativeCodeFourierTickets

#print axioms HaltingLCS.NativeCodeFourierTickets.tablePosition_get
#print axioms HaltingLCS.NativeCodeFourierTickets.tablePosition_injective
#print axioms HaltingLCS.NativeCodeFourierTickets.tablePosition_surjective
