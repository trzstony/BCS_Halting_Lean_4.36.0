module

public import Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect
import Mathlib.Tactic

/-! Deduplicate a numeric pair list in first appearance order by the
already checked ticket-key support machine. The original pair is
reconstructed by a polynomial-time search, not a large numeric index. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativePairSupport

open Turing.MultiTapeTM ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect

abbrev PairCode := ℕ × ℕ

def pairEncoding : PairCode ↪ List Bool := encPair encNat encNat

theorem pairEncoding_polytime :
    ComputableInPolyTime pairEncoding pairEncoding encBits := .of_eq (fun _ => rfl)

def pairTickets (xs : List PairCode) : Tickets :=
  xs.map (fun p => (pairEncoding p, 1))

theorem pairTickets_polytime :
    ComputableInPolyTime pairTickets (encList pairEncoding) ticketsEncoding :=
  ComputableInPolyTime.map (pairEncoding_polytime.prod (.const 1))

def searchPair (p : List PairCode × Key) : Option PairCode :=
  p.1.find? (fun x => pairEncoding x == p.2)

theorem searchPair_polytime :
    ComputableInPolyTime searchPair (encPair (encList pairEncoding) encBits)
      (encOption pairEncoding) := by
  apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst _ _)
  exact (pairEncoding_polytime.comp (ComputableInPolyTime.snd _ _)).beq
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))

def restore (p : List PairCode × Key) : PairCode := (searchPair p).getD (0, 0)

theorem restore_polytime :
    ComputableInPolyTime restore (encPair (encList pairEncoding) encBits) pairEncoding :=
  searchPair_polytime.optionGetDWithInput (.const (0, 0))

def firstPairs (xs : List PairCode) : List PairCode :=
  (firstTickets (pairTickets xs)).map (fun t => restore (xs, t.1))

theorem firstPairs_polytime :
    ComputableInPolyTime firstPairs (encList pairEncoding) (encList pairEncoding) := by
  unfold firstPairs
  apply ComputableInPolyTime.mapWithInput (firstTickets_polytime.comp pairTickets_polytime)
  apply restore_polytime.comp
  unfold ticketEncoding
  fun_prop

theorem restore_exact {xs : List PairCode} {q : Key} (hq : q ∈ xs.map pairEncoding) :
    pairEncoding (restore (xs, q)) = q := by
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hq
  unfold restore searchPair
  dsimp only
  cases h : xs.find? (fun x => pairEncoding x == q) with
  | none =>
    exact ((List.find?_eq_none.mp h) x hx (beq_iff_eq.mpr he)).elim
  | some y =>
    exact beq_iff_eq.mp (List.find?_some (p := fun t => pairEncoding t == q) h)

theorem firstPairs_key (xs : List PairCode) :
    (firstPairs xs).map pairEncoding = (firstTickets (pairTickets xs)).map Prod.fst := by
  unfold firstPairs
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  apply restore_exact
  have hp := (mem_firstKeys (pairTickets xs) t.1).mp (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simpa only [pairTickets, List.map_map, Function.comp_def] using hp

theorem firstPairs_nodup (xs : List PairCode) : (firstPairs xs).Nodup := by
  apply List.Nodup.of_map (f := pairEncoding)
  rw [firstPairs_key]
  exact firstTickets_nodup _

theorem mem_firstPairs (xs : List PairCode) (p : PairCode) : p ∈ firstPairs xs ↔ p ∈ xs := by
  rw [← List.mem_map_of_injective pairEncoding.injective,
    firstPairs_key, mem_firstKeys]
  simp only [pairTickets, List.map_map, Function.comp_def, List.mem_map_of_injective
    pairEncoding.injective]

end Papers.LowTotalDegree.ProjectionPCPNativePairSupport
