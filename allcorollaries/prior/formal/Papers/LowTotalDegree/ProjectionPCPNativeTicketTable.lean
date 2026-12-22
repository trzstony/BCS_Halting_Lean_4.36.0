module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import Mathlib.Tactic

/-! Native materialization of a finite list of compact short-verifier coin
tickets as an exact rational table. Keys are the visible question-pair
packet (and its deterministic predicate), never the private ticket. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeTicketTable

open Turing.MultiTapeTM

abbrev Key := List Bool
abbrev Ticket := Key × ℕ
abbrev Tickets := List Ticket
abbrev Row := Key × ℕ

def ticketEncoding : Ticket ↪ List Bool := encPair encBits encNat
def ticketsEncoding : Tickets ↪ List Bool := encList ticketEncoding
def indexedEncoding : (Ticket × ℕ) ↪ List Bool := encPair ticketEncoding encUnary
def indexInput : (Tickets × (Ticket × ℕ)) ↪ List Bool :=
  encPair ticketsEncoding indexedEncoding

/-- All denominators are positive on live tickets. An unreduced common
denominator avoids any need for a common-denominator search. -/
def denominator (t : Tickets) : ℕ := (t.map Prod.snd).prod

theorem denominator_polytime :
    ComputableInPolyTime denominator ticketsEncoding encNat :=
  ComputableInPolyTime.binary_prod.comp
    (ComputableInPolyTime.map (ComputableInPolyTime.snd encBits encNat))

def firstOccurrence (t : Tickets) (a : Ticket × ℕ) : Bool :=
  !(t.take a.2).any (fun b => b.1 == a.1.1)

theorem firstOccurrence_polytime :
    ComputableInPolyTime (fun p : Tickets × (Ticket × ℕ) => firstOccurrence p.1 p.2)
      indexInput encBool := by
  have hp : ComputableInPolyTime
      (fun p : Tickets × (Ticket × ℕ) => p.1.take p.2.2) indexInput ticketsEncoding := by
    unfold indexInput ticketsEncoding indexedEncoding ticketEncoding
    fun_prop
  have ht : ComputableInPolyTime (fun p : (Tickets × (Ticket × ℕ)) × Ticket =>
      p.2.1 == p.1.2.1.1) (encPair indexInput ticketEncoding) encBool := by
    unfold indexInput ticketsEncoding indexedEncoding ticketEncoding
    fun_prop
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hp ht)

def firstTickets (t : Tickets) : Tickets :=
  (t.zipIdx.filter (firstOccurrence t)).map Prod.fst

theorem firstTickets_polytime :
    ComputableInPolyTime firstTickets ticketsEncoding ticketsEncoding := by
  unfold firstTickets
  apply (ComputableInPolyTime.map (ComputableInPolyTime.fst ticketEncoding encUnary)).comp
  exact ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.zipIdx ticketEncoding) firstOccurrence_polytime

abbrev NumeratorInput := Tickets × Key

def numeratorInputEncoding : NumeratorInput ↪ List Bool := encPair ticketsEncoding encBits

/-- Multiply all denominators other than the one belonging to this ticket.
Using this product rather than division keeps the native backend minimal. -/
def otherDenominator (t : Tickets) (i : ℕ) : ℕ :=
  denominator (t.take i ++ t.drop (i + 1))

theorem otherDenominator_polytime :
    ComputableInPolyTime (fun p : Tickets × ℕ => otherDenominator p.1 p.2)
      (encPair ticketsEncoding encUnary) encNat := by
  apply denominator_polytime.comp
  unfold ticketsEncoding ticketEncoding
  fun_prop

def ticketNumerator (p : NumeratorInput) (a : Ticket × ℕ) : ℕ :=
  if a.1.1 == p.2 then otherDenominator p.1 a.2 else 0

theorem ticketNumerator_polytime :
    ComputableInPolyTime (fun p : NumeratorInput × (Ticket × ℕ) => ticketNumerator p.1 p.2)
      (encPair numeratorInputEncoding indexedEncoding) encNat := by
  have ht : ComputableInPolyTime (fun p : NumeratorInput × (Ticket × ℕ) =>
      p.2.1.1 == p.1.2) (encPair numeratorInputEncoding indexedEncoding) encBool := by
    unfold numeratorInputEncoding indexedEncoding ticketsEncoding ticketEncoding
    fun_prop
  have hd : ComputableInPolyTime (fun p : NumeratorInput × (Ticket × ℕ) =>
      (p.1.1, p.2.2)) (encPair numeratorInputEncoding indexedEncoding)
      (encPair ticketsEncoding encUnary) := by
    unfold numeratorInputEncoding indexedEncoding ticketsEncoding ticketEncoding
    fun_prop
  exact ht.ite (otherDenominator_polytime.comp hd) (.const 0)

def numerator (p : NumeratorInput) : ℕ := (p.1.zipIdx.map (ticketNumerator p)).sum

theorem numerator_polytime :
    ComputableInPolyTime numerator numeratorInputEncoding encNat := by
  apply ComputableInPolyTime.binary_sum.comp
  exact ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx ticketEncoding).comp (ComputableInPolyTime.fst _ _))
    ticketNumerator_polytime

def rows (t : Tickets) : List Row :=
  (firstTickets t).map (fun a => (a.1, numerator (t, a.1)))

theorem rows_polytime :
    ComputableInPolyTime rows ticketsEncoding (encList ticketEncoding) := by
  unfold rows
  apply ComputableInPolyTime.mapWithInput firstTickets_polytime
  have hx : ComputableInPolyTime (fun p : Tickets × Ticket => p.2.1)
      (encPair ticketsEncoding ticketEncoding) encBits := by
    unfold ticketsEncoding ticketEncoding
    fun_prop
  have hp : ComputableInPolyTime (fun p : Tickets × Ticket => (p.1, p.2.1))
      (encPair ticketsEncoding ticketEncoding) numeratorInputEncoding := by
    unfold numeratorInputEncoding ticketsEncoding ticketEncoding
    fun_prop
  exact hx.prod (numerator_polytime.comp hp)

def table (t : Tickets) : ℕ × List Row := (denominator t, rows t)

theorem table_polytime :
    ComputableInPolyTime table ticketsEncoding (encPair encNat (encList ticketEncoding)) :=
  denominator_polytime.prod rows_polytime

end Papers.LowTotalDegree.ProjectionPCPNativeTicketTable
