import NativeBinarySelection
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-! Correctness of native binary row selection. The pivot vectors are
working data only; all exported independent rows are original rows. -/

namespace HaltingLCS.NativeBinarySelection

open HaltingLCS.NativeCoefficientRows
open Submodule

abbrev F₂ := ZMod 2
abbrev V (n : ℕ) := Fin n → F₂

def bitValue (b : Bool) : F₂ := if b then 1 else 0

@[simp] theorem bitValue_false : bitValue false = 0 := rfl
@[simp] theorem bitValue_true : bitValue true = 1 := rfl

theorem bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

def rowVec (n : ℕ) (r : Row) : V n := fun i => bitValue (r.getD i.val false)

theorem rowVec_getElem {n : ℕ} {r : Row} (hr : r.length = n) (i : Fin n) :
    rowVec n r i = bitValue (r[i.val]'(by simpa [hr] using i.isLt)) := by
  exact congrArg bitValue (List.getD_eq_getElem r false (by simpa [hr] using i.isLt))

theorem rowVec_xor {n : ℕ} {r s : Row} (hr : r.length = n) (hs : s.length = n) :
    rowVec n (r.zipWith Bool.xor s) = rowVec n r + rowVec n s := by
  have hw : (r.zipWith Bool.xor s).length = n := by simp [List.length_zipWith, hr, hs]
  funext i
  change rowVec n (r.zipWith Bool.xor s) i = rowVec n r i + rowVec n s i
  rw [rowVec_getElem hw i, rowVec_getElem hr i, rowVec_getElem hs i,
    List.getElem_zipWith, bitValue_xor]

theorem rowVec_zero_iff {n : ℕ} {r : Row} (hr : r.length = n) :
    rowVec n r = 0 ↔ true ∉ r := by
  constructor
  · intro hz hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hv := congrFun hz (⟨i, by simpa [hr] using hi⟩ : Fin n)
    rw [rowVec_getElem hr, he] at hv
    exact one_ne_zero hv
  · intro hm
    funext i
    rw [rowVec_getElem hr]
    have hv : r[i.val]'(by simpa [hr] using i.isLt) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro he
      exact hm (List.mem_iff_getElem.mpr ⟨i.val, _, he⟩)
    rw [hv]
    rfl

theorem pivotAt_lt_iff_rowVec_ne_zero {n : ℕ} {r : Row} (hw : r.length = n) :
    pivotAt r < r.length ↔ rowVec n r ≠ 0 := by
  rw [pivotAt, List.idxOf_lt_length_iff, Ne, rowVec_zero_iff hw, not_not]

def rowFamily (n : ℕ) (rs : List Row) (i : Fin rs.length) : V n :=
  rowVec n (rs.get i)

def rowSet (n : ℕ) (rs : List Row) : Set (V n) :=
  {v | ∃ r ∈ rs, rowVec n r = v}

def rowSpace (n : ℕ) (rs : List Row) : Submodule F₂ (V n) :=
  span F₂ (rowSet n rs)

theorem rowSet_eq_range (n : ℕ) (rs : List Row) :
    rowSet n rs = Set.range (rowFamily n rs) := by
  ext v
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    exact ⟨i, by simpa only [rowFamily, hi] using h⟩
  · rintro ⟨i, rfl⟩
    exact ⟨rs.get i, List.get_mem .., rfl⟩

theorem rowSpace_eq_span_range (n : ℕ) (rs : List Row) :
    rowSpace n rs = span F₂ (Set.range (rowFamily n rs)) := by
  rw [rowSpace, rowSet_eq_range]

private theorem rowSet_cons (n : ℕ) (r : Row) (rs : List Row) :
    rowSet n (r :: rs) = insert (rowVec n r) (rowSet n rs) := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩
  · intro hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact ⟨r, List.mem_cons_self, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hv
      exact ⟨s, List.mem_cons_of_mem _ hs, rfl⟩

theorem rowSet_append (n : ℕ) (rs : List Row) (r : Row) :
    rowSet n (rs ++ [r]) = insert (rowVec n r) (rowSet n rs) := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩
    · rcases List.mem_singleton.mp hs with rfl
      exact Set.mem_insert _ _
  · intro hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact ⟨r, List.mem_append_right _ (by simp), rfl⟩
    · obtain ⟨s, hs, rfl⟩ := hv
      exact ⟨s, List.mem_append_left _ hs, rfl⟩

private theorem rowSpace_append (n : ℕ) (rs : List Row) (r : Row) :
    rowSpace n (rs ++ [r]) = (F₂ ∙ rowVec n r) ⊔ rowSpace n rs := by
  simp only [rowSpace, rowSet_append, span_insert]

private theorem rowSpace_nil (n : ℕ) : rowSpace n [] = ⊥ := by
  have hh : rowSet n [] = ∅ := by
    ext v
    simp [rowSet]
  rw [rowSpace, hh, span_empty]

private theorem rowVec_mem {n : ℕ} {r : Row} {rs : List Row} (h : r ∈ rs) :
    rowVec n r ∈ rowSpace n rs :=
  subset_span (show rowVec n r ∈ rowSet n rs from ⟨r, h, rfl⟩)

private def coord (n j : ℕ) : V n →ₗ[F₂] F₂ :=
  if hj : j < n then LinearMap.proj (⟨j, hj⟩ : Fin n) else 0

private theorem coord_rowVec {n j : ℕ} (hj : j < n) (r : Row) :
    coord n j (rowVec n r) = bitValue (r.getD j false) := by
  simp [coord, hj, rowVec]

private def clear (n : ℕ) (p : Pivot) : V n →ₗ[F₂] V n :=
  LinearMap.id - (coord n p.1).smulRight (rowVec n p.2)

private theorem clear_apply (n : ℕ) (p : Pivot) (v : V n) :
    clear n p v = v - coord n p.1 v • rowVec n p.2 := by
  simp [clear, LinearMap.smulRight_apply]

private theorem clear_rowVec {n : ℕ} {r : Row} {p : Pivot} (hj : p.1 < n)
    (hr : r.length = n) (hp : p.2.length = n) :
    rowVec n (eliminate r p) = clear n p (rowVec n r) := by
  rw [clear_apply, coord_rowVec hj]
  cases h : r.getD p.1 false with
  | false =>
    rw [eliminate, if_neg (by simpa only [h] using Bool.false_ne_true),
      bitValue_false, zero_smul, sub_zero]
  | true =>
    rw [eliminate, if_pos h, bitValue_true, one_smul, rowVec_xor hr hp]
    funext i
    change rowVec n r i + rowVec n p.2 i = rowVec n r i - rowVec n p.2 i
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private def reducer (n : ℕ) : Pivots → V n →ₗ[F₂] V n
  | [] => LinearMap.id
  | p :: ps => (reducer n ps).comp (clear n p)

private theorem reducer_apply_cons {n : ℕ} (p : Pivot) (ps : Pivots) (u : V n) :
    reducer n (p :: ps) u = reducer n ps (clear n p u) := rfl

def PivotValid (n : ℕ) (ps : Pivots) : Prop :=
  (∀ p ∈ ps, p.1 < n ∧ p.2.length = n ∧ p.2.getD p.1 false = true) ∧
  ps.Pairwise (fun p q => q.2.getD p.1 false = false)

private theorem pivotValid_tail {n : ℕ} {p : Pivot} {ps : Pivots}
    (h : PivotValid n (p :: ps)) : PivotValid n ps :=
  ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.2).2⟩

private theorem reducer_rowVec {n : ℕ} {ps : Pivots} (hv : PivotValid n ps)
    {r : Row} (hr : r.length = n) :
    rowVec n (reduce ps r) = reducer n ps (rowVec n r) := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hj, hp, _⟩ := hv.1 p (by simp)
    have hw : (eliminate r p).length = n :=
      (eliminate_length_eq r p (hp.trans hr.symm)).trans hr
    change rowVec n (reduce ps (eliminate r p)) = reducer n ps (clear n p (rowVec n r))
    rw [ih (pivotValid_tail hv) hw, clear_rowVec hj hr hp]

private def pivotSpace (n : ℕ) (ps : Pivots) : Submodule F₂ (V n) :=
  rowSpace n (ps.map Prod.snd)

private theorem pivot_mem {n : ℕ} {p : Pivot} {ps : Pivots} (hp : p ∈ ps) :
    rowVec n p.2 ∈ pivotSpace n ps := rowVec_mem (List.mem_map_of_mem hp)

private theorem pivot_tail_le (n : ℕ) (p : Pivot) (ps : Pivots) :
    pivotSpace n ps ≤ pivotSpace n (p :: ps) := by
  apply span_mono
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩

private theorem reducer_kills_pivot {n : ℕ} {ps : Pivots} (hv : PivotValid n ps)
    {p : Pivot} (hm : p ∈ ps) : reducer n ps (rowVec n p.2) = 0 := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨hq, _, hb⟩ := hv.1 q (by simp)
    rw [reducer_apply_cons, clear_apply, coord_rowVec hq]
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hb, bitValue_true, one_smul, sub_self, map_zero]
    · rw [(List.pairwise_cons.mp hv.2).1 p hm, bitValue_false, zero_smul, sub_zero]
      exact ih (pivotValid_tail hv) hm

private theorem pivotSpace_le_ker {n : ℕ} {ps : Pivots} (hv : PivotValid n ps) :
    pivotSpace n ps ≤ (reducer n ps).ker := by
  apply span_le.mpr
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact LinearMap.mem_ker.mpr (reducer_kills_pivot hv hp)

private theorem reducer_difference (n : ℕ) (ps : Pivots) (u : V n) :
    u - reducer n ps u ∈ pivotSpace n ps := by
  induction ps generalizing u with
  | nil =>
    change u - u ∈ pivotSpace n []
    rw [sub_self]
    exact zero_mem _
  | cons p ps ih =>
    have hmain : u - clear n p u ∈ pivotSpace n (p :: ps) := by
      rw [clear_apply, sub_sub_cancel]
      exact smul_mem _ _ (pivot_mem (by simp))
    have htail := pivot_tail_le n p ps (ih (clear n p u))
    rw [reducer_apply_cons]
    convert add_mem hmain htail using 1 <;> abel

private theorem coord_reducer_eq {n j : ℕ} (ps : Pivots) (u : V n)
    (hz : ∀ q ∈ ps, coord n j (rowVec n q.2) = 0) :
    coord n j (reducer n ps u) = coord n j u := by
  induction ps generalizing u with
  | nil => rfl
  | cons p ps ih =>
    rw [reducer_apply_cons, ih (clear n p u) (fun q hq => hz q (by simp [hq])),
      clear_apply, map_sub, map_smul, hz p (by simp), smul_zero, sub_zero]

private theorem coord_reducer_zero {n : ℕ} {ps : Pivots} (hv : PivotValid n ps)
    (u : V n) {p : Pivot} (hm : p ∈ ps) :
    coord n p.1 (reducer n ps u) = 0 := by
  induction ps generalizing u with
  | nil => contradiction
  | cons q qs ih =>
    rw [reducer_apply_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · have hq := hv.1 p (by simp)
      rw [coord_reducer_eq qs _ (fun q hq' => by
        rw [coord_rowVec hq.1, (List.pairwise_cons.mp hv.2).1 q hq', bitValue_false]),
        clear_apply, map_sub, map_smul, coord_rowVec hq.1, hq.2.2, bitValue_true]
      simp
    · exact ih (pivotValid_tail hv) (clear n q u) hm

private theorem pivotValid_append {n : ℕ} {ps : Pivots} (hv : PivotValid n ps)
    {r : Row} (hr : r.length = n) (hj : pivotAt (reduce ps r) < (reduce ps r).length) :
    PivotValid n (ps ++ [(pivotAt (reduce ps r), reduce ps r)]) := by
  let v := reduce ps r
  have hw : v.length = n :=
    (reduce_eq ps r (fun p hp => (hv.1 p hp).2.1.trans hr.symm)).trans hr
  have hbit : v.getD (pivotAt v) false = true := by
    rw [List.getD_eq_getElem v false hj]
    exact List.getElem_idxOf hj
  refine ⟨?_, List.pairwise_append.mpr ⟨hv.2, by simp, ?_⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hv.1 p hp
    · rcases List.mem_singleton.mp hp with rfl
      exact ⟨hw ▸ hj, hw, hbit⟩
  · intro p hp q hq
    rcases List.mem_singleton.mp hq with rfl
    have hz := coord_reducer_zero hv (rowVec n r) hp
    rw [← reducer_rowVec hv hr, coord_rowVec (hv.1 p hp).1] at hz
    change bitValue (v.getD p.1 false) = 0 at hz
    change v.getD p.1 false = false
    cases h : v.getD p.1 false <;> simp_all

private theorem independent_append {n : ℕ} {rs : List Row} {r : Row}
    (hi : LinearIndependent F₂ (rowFamily n rs))
    (hx : rowVec n r ∉ rowSpace n rs) :
    LinearIndependent F₂ (rowFamily n (rs ++ [r])) := by
  have hlen : (rs ++ [r]).length = rs.length + 1 := by simp
  let e : Fin (rs.length + 1) ≃ Fin (rs ++ [r]).length := finCongr hlen.symm
  apply (linearIndependent_equiv e).mp
  have heq : rowFamily n (rs ++ [r]) ∘ e = Fin.snoc (rowFamily n rs) (rowVec n r) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change rowVec n ((rs ++ [r])[rs.length]'(by simp)) =
        Fin.snoc (α := fun _ => V n) (rowFamily n rs) (rowVec n r) (Fin.last rs.length)
      rw [List.getElem_concat_length rfl, Fin.snoc_last]
    · change rowVec n ((rs ++ [r])[j.val]'(by have := j.isLt; simp)) =
        Fin.snoc (α := fun _ => V n) (rowFamily n rs) (rowVec n r) j.castSucc
      rw [List.getElem_append_left j.isLt, Fin.snoc_castSucc]
      rfl
  rw [heq]
  rw [rowSpace_eq_span_range] at hx
  exact hi.finSnoc hx

private theorem sup_singleton_eq_of_sub_mem {n : ℕ} (S : Submodule F₂ (V n))
    {u v : V n} (h : u - v ∈ S) : (F₂ ∙ u) ⊔ S = (F₂ ∙ v) ⊔ S := by
  have u_mem : u ∈ (F₂ ∙ v) ⊔ S := by
    have hv : v ∈ (F₂ ∙ v) ⊔ S := mem_sup_left (mem_span_singleton_self v)
    have hd : u - v ∈ (F₂ ∙ v) ⊔ S := mem_sup_right h
    convert add_mem hd hv using 1 <;> abel
  have v_mem : v ∈ (F₂ ∙ u) ⊔ S := by
    have hu : u ∈ (F₂ ∙ u) ⊔ S := mem_sup_left (mem_span_singleton_self u)
    have hd : u - v ∈ (F₂ ∙ u) ⊔ S := mem_sup_right h
    convert sub_mem hu hd using 1 <;> abel
  exact le_antisymm
    (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr u_mem)) le_sup_right)
    (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr v_mem)) le_sup_right)

structure Correct (n : ℕ) (rs : List Row) (st : State) : Prop where
  pivots_valid : PivotValid n st.1
  pivot_span : pivotSpace n st.1 = rowSpace n st.2
  retained_span : rowSpace n st.2 = rowSpace n rs
  independent : LinearIndependent F₂ (rowFamily n st.2)
  originals : st.2.Sublist rs

private theorem step_correct {n : ℕ} {rs : List Row} {st : State} (h : Correct n rs st)
    {r : Row} (hr : r.length = n) : Correct n (rs ++ [r]) (step n st r) := by
  let v := reduce st.1 r
  have hw : v.length = n :=
    (reduce_eq _ _ (fun p hp => (h.pivots_valid.1 p hp).2.1.trans hr.symm)).trans hr
  have hdiff : rowVec n r - rowVec n v ∈ pivotSpace n st.1 := by
    rw [reducer_rowVec h.pivots_valid hr]
    exact reducer_difference n st.1 (rowVec n r)
  by_cases hp : pivotAt v < v.length
  · have hx : rowVec n r ∉ rowSpace n st.2 := by
      intro hmem
      have hk := LinearMap.mem_ker.mp
        (pivotSpace_le_ker h.pivots_valid (h.pivot_span.symm ▸ hmem))
      apply (pivotAt_lt_iff_rowVec_ne_zero hw).mp hp
      rw [reducer_rowVec h.pivots_valid hr, hk]
    have hs : step n st r = (st.1 ++ [(pivotAt v, v)], st.2 ++ [r]) := by
      rw [step, if_pos hr]
      change (if pivotAt v < v.length then (st.1 ++ [(pivotAt v, v)], st.2 ++ [r])
        else st) = _
      rw [if_pos hp]
    rw [hs]
    refine ⟨pivotValid_append h.pivots_valid hr hp, ?_, ?_, independent_append h.independent hx, ?_⟩
    · change pivotSpace n (st.1 ++ [(pivotAt v, v)]) = rowSpace n (st.2 ++ [r])
      have hnew : pivotSpace n (st.1 ++ [(pivotAt v, v)]) =
          (F₂ ∙ rowVec n v) ⊔ pivotSpace n st.1 := by
        simp only [pivotSpace, List.map_append, List.map_cons, List.map_nil, rowSpace_append]
      rw [hnew, rowSpace_append, ← h.pivot_span]
      exact (sup_singleton_eq_of_sub_mem _ hdiff).symm
    · rw [rowSpace_append, rowSpace_append, h.retained_span]
    · exact h.originals.append (List.Sublist.refl [r])
  · have hz : rowVec n v = 0 :=
      not_not.mp (fun hne => hp ((pivotAt_lt_iff_rowVec_ne_zero hw).mpr hne))
    have hx : rowVec n r ∈ rowSpace n st.2 := by
      rw [hz, sub_zero, h.pivot_span] at hdiff
      exact hdiff
    have hs : step n st r = st := by
      rw [step, if_pos hr]
      change (if pivotAt v < v.length then (st.1 ++ [(pivotAt v, v)], st.2 ++ [r])
        else st) = _
      rw [if_neg hp]
    rw [hs]
    refine ⟨h.pivots_valid, h.pivot_span, ?_, h.independent, ?_⟩
    · change rowSpace n st.2 = span F₂ (rowSet n (rs ++ [r]))
      have hx' : rowVec n r ∈ span F₂ (rowSet n rs) := by
        change rowVec n r ∈ rowSpace n rs
        rwa [← h.retained_span]
      rw [rowSet_append, span_insert_eq_span hx']
      exact h.retained_span
    · exact h.originals.trans (List.prefix_append _ _).sublist

theorem scan_correct {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    Correct n rs (scan n rs) := by
  induction rs using List.reverseRecOn with
  | nil =>
    refine ⟨⟨by simp [scan], by simp [scan]⟩, rfl, rfl, ?_, List.Sublist.refl []⟩
    change LinearIndependent F₂ (rowFamily n [])
    letI : IsEmpty (Fin ([] : List Row).length) := ⟨fun i => by
      have hi := i.isLt
      simp at hi⟩
    exact linearIndependent_empty_type
  | append_singleton rs r ih =>
    have h := step_correct (ih fun s hs => hw s (List.mem_append_left _ hs))
      (hw r (List.mem_append_right _ (by simp)))
    simpa only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil] using h

theorem output_span {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    span F₂ (Set.range (rowFamily n (output (n, rs)).2.2.toList)) =
      span F₂ (Set.range (rowFamily n rs)) := by
  rw [← rowSpace_eq_span_range, ← rowSpace_eq_span_range]
  simpa only [output, List.toList_toArray] using (scan_correct rs hw).retained_span

theorem output_independent {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    LinearIndependent F₂ (rowFamily n (output (n, rs)).2.2.toList) := by
  simpa only [output, List.toList_toArray] using (scan_correct rs hw).independent

theorem output_sublist {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    (output (n, rs)).2.2.toList.Sublist rs := by
  simpa only [output, List.toList_toArray] using (scan_correct rs hw).originals

theorem output_rank {n : ℕ} (rs : List Row) (hw : ∀ r ∈ rs, r.length = n) :
    (output (n, rs)).2.1 = Module.finrank F₂ (rowSpace n rs) := by
  have h := finrank_span_eq_card (output_independent rs hw)
  rw [output_span rs hw, ← rowSpace_eq_span_range] at h
  simpa [output] using h.symm

end HaltingLCS.NativeBinarySelection

#print axioms HaltingLCS.NativeBinarySelection.output_span
#print axioms HaltingLCS.NativeBinarySelection.output_independent
#print axioms HaltingLCS.NativeBinarySelection.output_sublist
#print axioms HaltingLCS.NativeBinarySelection.output_rank
