module

public import Papers.LowTotalDegree.ProjectionPCPVisiblePacket
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import Mathlib.Tactic

/-! Decode the three literal visible packet fields and retain their
integer numerator. No private sampling field is part of this row. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeTableUnpack

open Turing.MultiTapeTM ProjectionPCPNativeTicketTable ProjectionPCPShortNativeSlots
open ProjectionPCPNativeTicketCorrect ProjectionPCPVisiblePacket

abbrev VisibleRow := Key × Key × List Bool × ℕ

def visibleRowEncoding : VisibleRow ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits encNat))

def unpack (r : Row) : VisibleRow :=
  (unframe r.1, unframe (dropFrame r.1), dropFrame (dropFrame r.1), r.2)

theorem unpack_polytime : ComputableInPolyTime unpack ticketEncoding visibleRowEncoding := by
  have h := ComputableInPolyTime.fst encBits encNat
  have h' := ComputableInPolyTime.dropFrame.comp h
  exact (ComputableInPolyTime.unframe.comp h).prod
    ((ComputableInPolyTime.unframe.comp h').prod
      ((ComputableInPolyTime.dropFrame.comp h').prod (ComputableInPolyTime.snd encBits encNat)))

theorem unpack_exact (x y : Key) (c : List Bool) (n : ℕ) :
    unpack (visibleKey (x, y, c), n) = (x, y, c, n) := by
  simp [unpack, visibleKey]

def unpackTable (t : ℕ × List Row) : ℕ × List VisibleRow :=
  (t.1, t.2.map unpack)

theorem unpackTable_polytime :
    ComputableInPolyTime unpackTable (encPair encNat ticketsEncoding)
      (encPair encNat (encList visibleRowEncoding)) :=
  (ComputableInPolyTime.fst _ _).prod
    ((ComputableInPolyTime.map unpack_polytime).comp (ComputableInPolyTime.snd _ _))

abbrev TypedRow := Key × Key × (Fin 4 → Bool) × ℕ

noncomputable def typedRowEncoding : TypedRow ↪ List Bool :=
  encPair encBits (encPair encBits (encPair (encPi encBool) encNat))

def decodeColumn (l : List Bool) (i : Fin 4) : Bool :=
  l.getD i.val false

theorem decodeColumn_polytime : ComputableInPolyTime decodeColumn encBits (encPi encBool) := by
  apply ComputableInPolyTime.pi
  intro i
  exact ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.id' (encIn := encBits))
    (ComputableInPolyTime.const i.val) false

@[simp] theorem decodeColumn_ofFn (c : Fin 4 → Bool) : decodeColumn (List.ofFn c) = c := by
  funext i
  fin_cases i <;> rfl

def unpackTyped (r : Row) : TypedRow :=
  let u := unpack r
  (u.1, u.2.1, decodeColumn u.2.2.1, u.2.2.2)

theorem unpackTyped_polytime :
    ComputableInPolyTime unpackTyped ticketEncoding typedRowEncoding := by
  have h : ComputableInPolyTime
      (fun u : VisibleRow =>
        (u.1, u.2.1, decodeColumn u.2.2.1, u.2.2.2))
      visibleRowEncoding typedRowEncoding := by
    have hx : ComputableInPolyTime (fun u : VisibleRow => u.1) visibleRowEncoding encBits := by
      unfold visibleRowEncoding
      fun_prop
    have hy : ComputableInPolyTime (fun u : VisibleRow => u.2.1) visibleRowEncoding encBits := by
      unfold visibleRowEncoding
      fun_prop
    have hc : ComputableInPolyTime (fun u : VisibleRow => u.2.2.1) visibleRowEncoding encBits := by
      unfold visibleRowEncoding
      fun_prop
    have hn : ComputableInPolyTime (fun u : VisibleRow => u.2.2.2) visibleRowEncoding encNat := by
      unfold visibleRowEncoding
      fun_prop
    exact hx.prod (hy.prod ((decodeColumn_polytime.comp hc).prod hn))
  exact h.comp unpack_polytime

theorem unpackTyped_exact (x y : Key) (c : Fin 4 → Bool) (n : ℕ) :
    unpackTyped (visibleKey (x, y, List.ofFn c), n) = (x, y, c, n) := by
  unfold unpackTyped
  rw [unpack_exact]
  simp only [decodeColumn_ofFn]

def typedRows (t : ℕ × List Row) : List TypedRow := t.2.map unpackTyped

theorem typedRows_polytime : ComputableInPolyTime typedRows
    (encPair encNat ticketsEncoding) (encList typedRowEncoding) :=
  (ComputableInPolyTime.map unpackTyped_polytime).comp (ComputableInPolyTime.snd _ _)

variable {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key)
  (col : X → Y → Fin 4 → Bool)
  (ts : Tickets) (hs : ∀ t ∈ ts, ∃ p : X × Y, t.1 = packetKey xe ye col p)

include hs

theorem unpacked_valid (r : VisibleRow) (hr : r ∈ (unpackTable (table ts)).2) :
    ∃ x y, r.1 = xe x ∧ r.2.1 = ye y ∧ r.2.2.1 = List.ofFn (col x y) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  change a ∈ rows ts at ha
  unfold rows at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hm : b.1 ∈ (firstTickets ts).map Prod.fst := List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨t, ht, he⟩ := List.mem_map.mp ((mem_firstKeys ts b.1).mp hm)
  obtain ⟨⟨x,y⟩, hp⟩ := hs t ht
  have hkey : b.1 = visibleKey (xe x, ye y, List.ofFn (col x y)) := he.symm.trans hp
  rw [hkey, unpack_exact]
  exact ⟨x, y, rfl, rfl, rfl⟩

end Papers.LowTotalDegree.ProjectionPCPNativeTableUnpack
