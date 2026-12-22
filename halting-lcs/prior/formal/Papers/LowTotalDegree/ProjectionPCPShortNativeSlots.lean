module

public import Papers.LowTotalDegree.ProjectionPCPShortNativeRead
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketTable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import Mathlib.Tactic

/-! Emit every uniform checked-slot ticket of one literal short-game
question, with the exact visible projection column embedded in its row. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPShortNativeSlots

open Turing.MultiTapeTM Papers.LowTotalDegree.Tuple
open ProjectionPCPShortVerifier ProjectionPCPShortNativeRead ProjectionPCPNativeTicketTable

abbrev PackedRow := KindWire × (Key × List Key)
abbrev Input := PackedRow × ℕ

def rowEncoding : PackedRow ↪ List Bool :=
  encPair kindEncoding (encPair encBits (encList encBits))

def inputEncoding : Input ↪ List Bool :=
  encPair rowEncoding encNat

def visibleKey : (Key × Key × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

theorem visibleKey_polytime :
    ComputableInPolyTime visibleKey visibleKey encBits :=
  .of_eq (fun _ => rfl)

def slotFin (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

theorem slotFin_polytime : ComputableInPolyTime slotFin encUnary (encFinEnum (Fin 3)) :=
  ComputableInPolyTime.unary_finMod (by decide) _

def slotTicket (p : Input × (Key × ℕ)) : Ticket :=
  (visibleKey (p.1.1.2.1, p.2.1, column (p.1.1.1, slotFin p.2.2)), p.1.2)

def slotInputEncoding : (Input × (Key × ℕ)) ↪ List Bool :=
  encPair inputEncoding (encPair encBits encUnary)

theorem slotTicket_polytime : ComputableInPolyTime slotTicket slotInputEncoding ticketEncoding := by
  have ha : ComputableInPolyTime (fun p : Input × (Key × ℕ) => p.1.1.2.1)
      slotInputEncoding encBits := by
    unfold slotInputEncoding inputEncoding rowEncoding
    fun_prop
  have hb : ComputableInPolyTime (fun p : Input × (Key × ℕ) => p.2.1)
      slotInputEncoding encBits := by unfold slotInputEncoding; fun_prop
  have hk : ComputableInPolyTime (fun p : Input × (Key × ℕ) => p.1.1.1)
      slotInputEncoding kindEncoding := by
    unfold slotInputEncoding inputEncoding rowEncoding
    fun_prop
  have hi : ComputableInPolyTime (fun p : Input × (Key × ℕ) => p.2.2)
      slotInputEncoding encUnary := by unfold slotInputEncoding; fun_prop
  have hd : ComputableInPolyTime (fun p : Input × (Key × ℕ) => p.1.2)
      slotInputEncoding encNat := by unfold slotInputEncoding inputEncoding; fun_prop
  have ht := column_polytime.comp (hk.prod (slotFin_polytime.comp hi))
  exact (visibleKey_polytime.comp (ha.prod (hb.prod ht))).prod hd

def rowTickets (p : Input) : Tickets :=
  (p.1.2.2.zipIdx).map (fun s => slotTicket (p, s))

theorem rowTickets_polytime :
    ComputableInPolyTime rowTickets inputEncoding ticketsEncoding := by
  unfold rowTickets ticketsEncoding
  apply ComputableInPolyTime.mapWithInput _ slotTicket_polytime
  apply (ComputableInPolyTime.zipIdx encBits).comp
  unfold inputEncoding rowEncoding
  fun_prop

variable {Name : Type} {I : Name → Type}

theorem rowTickets_exact (q : AliceQuestion I) (qKey : Key)
    (coordKey : Coordinate I → Key) (d : ℕ) :
    rowTickets ((kindWire q, qKey, List.ofFn (fun i => coordKey (q.position i))), d) =
      List.ofFn (fun i : Fin q.arity =>
        (visibleKey (qKey, coordKey (q.position i),
          List.ofFn (fun a => nativeFieldBit (projectedBit q (q.position i) a))), d)) := by
  apply List.ext_getElem (by simp [rowTickets])
  intro i hi hi'
  have hit : i < q.arity := by simpa using hi'
  have hf : slotFin i = Fin.castLE (arity_le q) ⟨i, hit⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (hit.trans_le (arity_le q))
  simp only [rowTickets, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn,
    Nat.zero_add, slotTicket, hf, column_exact]

end Papers.LowTotalDegree.ProjectionPCPShortNativeSlots
