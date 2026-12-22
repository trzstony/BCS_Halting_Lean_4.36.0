module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeSlots
import Mathlib.Tactic

/-! Native visible encoding of a short-game row and its coordinates.
Only the branch, ordered positions and exact finite predicate are encoded. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeRowCodec

open Turing.MultiTapeTM
open ProjectionPCPNativeTicketTable ProjectionPCPShortNativeRead ProjectionPCPShortNativeSlots

abbrev CoordinateWire := Key × List Bool
abbrev RowWire := Fin 3 × (KindWire × List CoordinateWire)

def coordEncoding : CoordinateWire ↪ List Bool := encPair encBits encBits

def rowWireEncoding : RowWire ↪ List Bool :=
  encPair (encFinEnum (Fin 3)) (encPair kindEncoding (encList coordEncoding))

theorem coordEncoding_polytime :
    ComputableInPolyTime coordEncoding coordEncoding encBits := .of_eq (fun _ => rfl)

theorem rowWireEncoding_polytime :
    ComputableInPolyTime rowWireEncoding rowWireEncoding encBits := .of_eq (fun _ => rfl)

def packed (r : RowWire) : PackedRow :=
  (r.2.1, rowWireEncoding r, r.2.2.map coordEncoding)

theorem packed_polytime : ComputableInPolyTime packed rowWireEncoding rowEncoding := by
  have hk : ComputableInPolyTime (fun r : RowWire => r.2.1) rowWireEncoding kindEncoding := by
    unfold rowWireEncoding
    fun_prop
  have hp : ComputableInPolyTime (fun r : RowWire => r.2.2) rowWireEncoding
      (encList coordEncoding) := by
    unfold rowWireEncoding
    fun_prop
  exact hk.prod (rowWireEncoding_polytime.prod
    ((ComputableInPolyTime.map coordEncoding_polytime).comp hp))

def emitRow (p : RowWire × ℕ) : Tickets := rowTickets (packed p.1, p.2)

theorem emitRow_polytime :
    ComputableInPolyTime emitRow (encPair rowWireEncoding encNat) ticketsEncoding :=
  rowTickets_polytime.comp
    ((packed_polytime.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

def tripleRow (p : Fin 3 × (Key × (List Bool × List Bool))) : RowWire :=
  let name := p.2.1
  let a := p.2.2.1
  let b := p.2.2.2
  (p.1, .inl false, [(name, a), (name, b), (name, a.zipWith Bool.xor b)])

def tripleInputEncoding : (Fin 3 × (Key × (List Bool × List Bool))) ↪ List Bool :=
  encPair (encFinEnum (Fin 3)) (encPair encBits (encPair encBits encBits))

theorem tripleRow_polytime :
    ComputableInPolyTime tripleRow tripleInputEncoding rowWireEncoding := by
  have h₀ : ComputableInPolyTime (fun p : Fin 3 × (Key × (List Bool × List Bool)) => p.2.1)
      tripleInputEncoding encBits := by unfold tripleInputEncoding; fun_prop
  have h₁ : ComputableInPolyTime (fun p : Fin 3 × (Key × (List Bool × List Bool)) => p.2.2.1)
      tripleInputEncoding encBits := by unfold tripleInputEncoding; fun_prop
  have h₂ : ComputableInPolyTime (fun p : Fin 3 × (Key × (List Bool × List Bool)) => p.2.2.2)
      tripleInputEncoding encBits := by unfold tripleInputEncoding; fun_prop
  have h₃ := ComputableInPolyTime.bitsZipWithInput Bool.xor h₁ h₂
  unfold tripleRow rowWireEncoding
  have ha : ComputableInPolyTime
      (fun p : Fin 3 × (Key × (List Bool × List Bool)) => (p.2.1, p.2.2.1))
      tripleInputEncoding coordEncoding := h₀.prod h₁
  have hb : ComputableInPolyTime
      (fun p : Fin 3 × (Key × (List Bool × List Bool)) => (p.2.1, p.2.2.2))
      tripleInputEncoding coordEncoding := h₀.prod h₂
  have hc : ComputableInPolyTime
      (fun p : Fin 3 × (Key × (List Bool × List Bool)) => (p.2.1, p.2.2.1.zipWith Bool.xor p.2.2.2))
      tripleInputEncoding coordEncoding := h₀.prod h₃
  have hnil : ComputableInPolyTime (fun _ => ([] : List CoordinateWire))
      tripleInputEncoding (encList coordEncoding) := .const []
  let add := ComputableInPolyTime.cons coordEncoding
  have ht := add.comp (hc.prod hnil)
  have ht' := add.comp (hb.prod ht)
  have hL := add.comp (ha.prod ht')
  exact (ComputableInPolyTime.fst _ _).prod
    ((ComputableInPolyTime.const (.inl false : KindWire)).prod hL)

end Papers.LowTotalDegree.ProjectionPCPShortNativeRowCodec
