module

public import Papers.LowTotalDegree.ProjectionPCPExplicitProjection
public import Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect
import Mathlib.Tactic

/-! A finite reciprocal-weight sampler can be passed straight to the
native explicit table, regardless of the order of its private tickets. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNativeTicketPush

open Finset ProjectionPCPExplicitProjection
open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect

variable {Ω X Y : Type} [Fintype Ω] (questions : Ω → X × Y)
variable (den : Ω → ℕ) (key : Left questions × Right questions ↪ Key)

def reciprocalTicket (e : Ω) : Ticket := (key (packed questions e), den e)

def reciprocalTickets : Tickets := (univ : Finset Ω).toList.map
  (reciprocalTicket questions den key)

theorem reciprocalTickets_positive (h : ∀ e, 0 < den e) :
    ∀ a ∈ reciprocalTickets questions den key, 0 < a.2 := by
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact h e

open scoped Classical in
theorem reciprocalTicket_weight (e : Ω) (x : Left questions) (y : Right questions) :
    ticketWeight (key (x, y)) (reciprocalTicket questions den key e) =
      if packed questions e = (x, y) then (den e : ℚ)⁻¹ else 0 := by
  classical
  unfold reciprocalTicket ticketWeight
  by_cases h : packed questions e = (x, y)
  · simp only [h, beq_self_eq_true, ↓reduceIte, one_div]
  · have hk : key (packed questions e) ≠ key (x, y) := fun he => h (key.injective he)
    simp [h, hk]

theorem reciprocalTickets_weight (x : Left questions) (y : Right questions) :
    originalWeight (reciprocalTickets questions den key) (key (x, y)) =
      namedMass questions (fun e => (den e : ℚ)⁻¹) x y := by
  classical
  unfold originalWeight reciprocalTickets
  rw [List.map_map, Finset.sum_map_toList]
  unfold namedMass
  exact sum_congr rfl (fun e _ => reciprocalTicket_weight questions den key e x y)

theorem table_correct_of_perm (ts : Tickets) (hd : ∀ e, 0 < den e)
    (h : ts.Perm (reciprocalTickets questions den key))
    (x : Left questions) (y : Right questions) :
    tableWeight (table ts) (key (x, y)) = namedMass questions (fun e => (den e : ℚ)⁻¹) x y := by
  have hp : ∀ a ∈ ts, 0 < a.2 := fun a ha =>
    reciprocalTickets_positive questions den key hd a (h.mem_iff.mp ha)
  rw [tableWeight_exact ts hp, ← reciprocalTickets_weight questions den key x y]
  exact (h.map (ticketWeight (key (x, y)))).sum_eq

end Papers.LowTotalDegree.ProjectionPCPNativeTicketPush
