module

public import Papers.LowTotalDegree.ProjectionPCPTableAlphabets
import Mathlib.Tactic

/-! Exact correspondence between the retained rational rows and positive
source edges. This gives the base-row condition for folded repetition. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPTableEdgeCorrespondence

open ProjectionPCPNativeTicketTable ProjectionPCPNativeTicketCorrect
open ProjectionPCPVisiblePacket ProjectionPCPTableAlphabets

theorem mass_of_row (ts : Tickets) (r : Row) (hr : r ∈ rows ts) :
    tableWeight (table ts) r.1 = r.2 / (denominator ts : ℚ) := by
  have rowNumerator (r' : Row) (hr' : r' ∈ rows ts) : r'.2 = numerator (ts, r'.1) := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr'
    rfl
  unfold tableWeight table
  split
  next h => exact (List.find?_eq_none.mp h) r hr (by simp) |>.elim
  next a ha =>
    have hk : a.1 = r.1 := beq_iff_eq.mp (List.find?_some (p := fun r' : Row => r'.1 == r.1) ha)
    rw [rowNumerator a (List.mem_of_find?_eq_some ha), rowNumerator r hr, hk]

theorem mass_pos_of_key (ts : Tickets) (hp : ∀ t ∈ ts, 0 < t.2) (key : Key)
    (h : key ∈ ts.map Prod.fst) :
    0 < tableWeight (table ts) key := by
  rw [tableWeight_exact ts hp]
  obtain ⟨t, ht, he⟩ := List.mem_map.mp h
  have htPos : 0 < ticketWeight key t := by
    unfold ticketWeight
    rw [he]
    simp only [beq_self_eq_true, ↓reduceIte]
    positivity [hp t ht]
  have hnon : ∀ a ∈ ts.map (ticketWeight key), 0 ≤ a := by
    intro a ha
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp ha
    unfold ticketWeight
    split <;> positivity
  exact htPos.trans_le (List.single_le_sum hnon _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem key_of_mass_pos (ts : Tickets) (key : Key) (hw : 0 < tableWeight (table ts) key) :
    key ∈ ts.map Prod.fst := by
  by_contra h
  have h0 : tableWeight (table ts) key = 0 :=
    ProjectionPCPVisibleTableRead.tableWeight_eq_zero ts key
      (fun t ht he => h (List.mem_map.mpr ⟨t, ht, he⟩))
  exact hw.ne' h0

end Papers.LowTotalDegree.ProjectionPCPTableEdgeCorrespondence
