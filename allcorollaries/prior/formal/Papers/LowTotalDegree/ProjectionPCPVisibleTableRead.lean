module

public import Papers.LowTotalDegree.ProjectionPCPVisiblePacket
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect
import Mathlib.Tactic

/-! Read a rational projection table from the two visible words alone.
All sixteen Boolean columns can be tried, with no mathematical column
oracle. In an exact table, only one candidate has nonzero mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPVisibleTableRead

open Finset ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPShortNativeSlots ProjectionPCPVisiblePacket

abbrev Column := Fin 4 → Bool

def candidate (t : ℕ × List Row) (x y : Key) (c : Column) : ℚ :=
  tableWeight t (visibleKey (x, y, List.ofFn c))

def readMass (t : ℕ × List Row) (x y : Key) : ℚ :=
  ∑ c : Column, candidate t x y c

def oneMass (t : ℕ × List Row) (x y : Key) (a : Fin 4) : ℚ :=
  ∑ c : Column, if c a then candidate t x y c else 0

def readBit (t : ℕ × List Row) (x y : Key) (a : Fin 4) : Bool :=
  decide (0 < oneMass t x y a)

theorem tableWeight_eq_zero (ts : Tickets) (key : Key) (h : ∀ t ∈ ts, t.1 ≠ key) :
    tableWeight (table ts) key = 0 := by
  unfold tableWeight table
  have hz : (rows ts).find? (fun r => r.1 == key) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    unfold rows at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have hm : a.1 ∈ (firstTickets ts).map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
    have hm' := (mem_firstKeys ts a.1).mp hm
    obtain ⟨a', ha', he⟩ := List.mem_map.mp hm'
    simpa only [beq_iff_eq] using he ▸ h a' ha'
  rw [hz]

variable {X Y : Type} (xe : X ↪ Key) (ye : Y ↪ Key) (col : X → Y → Column)
variable (ts : Tickets)
  (hs : ∀ t ∈ ts, ∃ p : X × Y, t.1 = packetKey xe ye col p)
include hs

theorem wrongCandidate_zero (x : X) (y : Y) (b : Column) (hb : b ≠ col x y) :
    candidate (table ts) (xe x) (ye y) b = 0 := by
  apply tableWeight_eq_zero
  intro t ht
  obtain ⟨p, hp⟩ := hs t ht
  rw [hp]
  exact wrongColumn_not_in_key_range xe ye col x y b hb p

theorem readMass_eq (x : X) (y : Y) :
    readMass (table ts) (xe x) (ye y) = tableWeight (table ts) (packetKey xe ye col (x, y)) := by
  classical
  unfold readMass
  exact sum_eq_single (col x y) (fun b _ hb => wrongCandidate_zero xe ye col ts hs x y b hb)
    (fun h => (h (mem_univ _)).elim)

theorem oneMass_eq (x : X) (y : Y) (a : Fin 4) :
    oneMass (table ts) (xe x) (ye y) a =
      if col x y a then tableWeight (table ts) (packetKey xe ye col (x, y)) else 0 := by
  classical
  unfold oneMass
  refine sum_eq_single (col x y) ?_ (fun h => (h (mem_univ _)).elim)
  intro b _ hb
  rw [wrongCandidate_zero xe ye col ts hs x y b hb]
  split <;> rfl

theorem readBit_eq_of_pos (x : X) (y : Y) (a : Fin 4)
    (hp : 0 < tableWeight (table ts) (packetKey xe ye col (x, y))) :
    readBit (table ts) (xe x) (ye y) a = col x y a := by
  unfold readBit
  rw [oneMass_eq xe ye col ts hs]
  cases col x y a <;> simp [hp]

end Papers.LowTotalDegree.ProjectionPCPVisibleTableRead
