module

public import Papers.LowTotalDegree.ProjectionPCPNativeTicketTable
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-! Exact semantics of the native rational table: each visible key has
one row, and all private-ticket multiplicities are added in that row. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect

open ProjectionPCPNativeTicketTable

theorem firstOccurrence_iff (t : Tickets) (a : Ticket) (i : ℕ) :
    firstOccurrence t (a, i) = true ↔ ∀ b ∈ t.take i, b.1 ≠ a.1 := by
  simp [firstOccurrence, List.any_eq_false]

private theorem kept_index_eq (t : Tickets) (a : Ticket × ℕ)
    (ha : a ∈ t.zipIdx.filter (firstOccurrence t)) :
    t.findIdx (fun b => b.1 == a.1.1) = a.2 := by
  obtain ⟨hz, hk⟩ := List.mem_filter.mp ha
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hz)
  apply (List.findIdx_eq hi).mpr
  refine ⟨by simp [ha], fun j hj => ?_⟩
  have hb : t[j] ∈ t.take a.2 := List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  have hn := (firstOccurrence_iff t a.1 a.2).mp hk _ hb
  simp [hn]

theorem firstTickets_nodup (t : Tickets) : (firstTickets t |>.map Prod.fst).Nodup := by
  rw [firstTickets, List.map_map]
  let L := t.zipIdx.filter (firstOccurrence t)
  have hi : (t.zipIdx.map Prod.snd).Nodup := by simp [List.nodup_range']
  have hN : L.Nodup := (hi.of_map _).filter _
  apply hN.map_on
  intro a ha b hb hab
  have ha' := kept_index_eq t a ha
  have hb' := kept_index_eq t b hb
  change a.1.1 = b.1.1 at hab
  rw [hab, hb'] at ha'
  have ha₀ := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp ha).1
  have hb₀ := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hb).1
  rw [← ha', hb₀, Option.some.injEq] at ha₀
  exact Prod.ext ha₀.symm ha'.symm

theorem mem_firstKeys (t : Tickets) (key : Key) :
    key ∈ (firstTickets t).map Prod.fst ↔ key ∈ t.map Prod.fst := by
  constructor
  · rw [firstTickets, List.map_map]
    rintro h
    obtain ⟨a, ha, hk⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨a.1, List.fst_mem_of_mem_zipIdx (List.mem_filter.mp ha).1, hk⟩
  · intro hm
    obtain ⟨a, ha, hk⟩ := List.mem_map.mp hm
    let i := t.findIdx (fun b => b.1 == key)
    have hi : i < t.length := List.findIdx_lt_length_of_exists ⟨a, ha, by simp [hk]⟩
    have hkey : t[i].1 = key := beq_iff_eq.mp (List.findIdx_getElem (w := hi))
    have hz : (t[i], i) ∈ t.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩)
    have hFirst : firstOccurrence t (t[i], i) = true := by
      apply (firstOccurrence_iff _ _ _).mpr
      intro b hb he
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hb
      have hj' : j < i := by omega
      have hh : (t[j].1 == key) = false := List.not_of_lt_findIdx hj'
      simp [he, hkey] at hh
    rw [firstTickets, List.map_map]
    exact List.mem_map.mpr ⟨(t[i], i), List.mem_filter.mpr ⟨hz, hFirst⟩, hkey⟩

theorem denominator_pos (t : Tickets) (ht : ∀ a ∈ t, 0 < a.2) : 0 < denominator t := by
  unfold denominator
  induction t with
  | nil => exact Nat.zero_lt_one
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (ht a (by simp)) (ih (fun b hb => ht b (by simp [hb])))

theorem otherDenominator_mul (t : Tickets) (a : Ticket × ℕ) (ha : a ∈ t.zipIdx) :
    otherDenominator t a.2 * a.1.2 = denominator t := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp ha)
  have ht : t.take a.2 ++ a.1 :: t.drop (a.2 + 1) = t := by
    rw [← List.singleton_append, ← List.append_assoc, ← he, ← List.take_succ_eq_append_getElem hi,
      List.take_append_drop]
  unfold otherDenominator denominator
  conv_rhs => rw [← ht]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  ring

def ticketWeight (key : Key) (a : Ticket) : ℚ :=
  if a.1 == key then 1 / (a.2 : ℚ) else 0

def originalWeight (t : Tickets) (key : Key) : ℚ :=
  (t.map (ticketWeight key)).sum

theorem numerator_ratio (t : Tickets) (ht : ∀ a ∈ t, 0 < a.2) (key : Key) :
    (numerator (t, key) : ℚ) / (denominator t : ℚ) = originalWeight t key := by
  have hD : (denominator t : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos t ht).ne'
  have he (a : Ticket × ℕ) (ha : a ∈ t.zipIdx) :
      (ticketNumerator (t, key) a : ℚ) / (denominator t : ℚ) = ticketWeight key a.1 := by
    unfold ticketNumerator ticketWeight
    split
    · have hn : (a.1.2 : ℚ) ≠ 0 := by
        exact_mod_cast (ht _ (List.fst_mem_of_mem_zipIdx ha)).ne'
      field_simp
      exact_mod_cast otherDenominator_mul t a ha
    · simp
  unfold numerator originalWeight
  rw [Nat.cast_list_sum]
  simp only [List.map_map, Function.comp_def, div_eq_mul_inv, ← List.sum_map_mul_right]
  have hmap :
      (t.zipIdx.map fun a => (ticketNumerator (t, key) a : ℚ) * (denominator t : ℚ)⁻¹) =
        t.zipIdx.map (fun a => ticketWeight key a.1) := by
    apply List.map_congr_left
    intro a ha
    simpa only [div_eq_mul_inv] using he a ha
  rw [hmap]
  change (List.map (ticketWeight key ∘ Prod.fst) t.zipIdx).sum = _
  rw [← List.map_map, List.zipIdx_map_fst]

def tableWeight (v : ℕ × List Row) (key : Key) : ℚ :=
  match v.2.find? (fun row => row.1 == key) with
  | none => 0
  | some row => row.2 / (v.1 : ℚ)

theorem rows_nodup (t : Tickets) : ((rows t).map Prod.fst).Nodup := by
  simpa only [rows, List.map_map, Function.comp_def] using firstTickets_nodup t

theorem tableWeight_exact (t : Tickets) (ht : ∀ a ∈ t, 0 < a.2) (key : Key) :
    tableWeight (table t) key = originalWeight t key := by
  unfold tableWeight table
  cases h : (rows t).find? (fun row => row.1 == key) with
  | none =>
    have hn : ∀ a ∈ t, a.1 ≠ key := by
      intro a ha he
      have hm := (mem_firstKeys t key).mpr (List.mem_map.mpr ⟨a, ha, he⟩)
      obtain ⟨b, hb, hk⟩ := List.mem_map.mp hm
      have hr : (b.1, numerator (t, b.1)) ∈ rows t := List.mem_map.mpr ⟨b, hb, rfl⟩
      exact (List.find?_eq_none.mp h _ hr) (by simp [hk])
    unfold originalWeight
    have hz : t.map (ticketWeight key) = t.map (fun _ => (0 : ℚ)) := by
      apply List.map_congr_left
      intro a ha
      simp [ticketWeight, hn a ha]
    rw [hz]
    simp
  | some row =>
    have hm := List.mem_of_find?_eq_some h
    have hbit : (row.1 == key) = true :=
      List.find?_some (p := fun a : Row => a.1 == key) h
    have hk : row.1 = key := beq_iff_eq.mp hbit
    unfold rows at hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact (hk ▸ numerator_ratio t ht a.1)

end Papers.LowTotalDegree.ProjectionPCPNativeTicketCorrect
