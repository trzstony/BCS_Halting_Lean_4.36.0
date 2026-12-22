module

public import Papers.LowTotalDegree.BCSHalting.BinaryFrameTransitivity
import Mathlib.Tactic

/-! Exact span geometry of the weak-set and three parity rows in the binary
column correction. No sampler or probabilistic incidence assumptions enter. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryBLRRows

open BinaryAdaptedCoordinates BinaryFrameTransitivity

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "V" => Columns (I := I)

def line (a : V) : Submodule (ZMod 2) V := ZMod 2 ∙ a

def plane (a b : V) : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {a, b}


omit [Fintype I] [DecidableEq I] in
theorem add_self (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

omit [Fintype I] [DecidableEq I] in
theorem mem_line {a x : V} : x ∈ line a ↔ x = 0 ∨ x = a := by
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h with rfl | rfl <;> simp
  · rintro (h | h) <;> rw [h]
    · exact (line a).zero_mem
    · exact Submodule.subset_span (Set.mem_singleton a)

omit [Fintype I] [DecidableEq I] in
theorem mem_plane {a b x : V} : x ∈ plane a b ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
  constructor
  · intro hx
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
    have h (e : ZMod 2) : e = 0 ∨ e = 1 := by
      fin_cases e
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h c with rfl | rfl <;> rcases h d with rfl | rfl <;> simp
  · rintro (h | h | h | h) <;> rw [h]
    · exact (plane a b).zero_mem
    · exact Submodule.subset_span (Set.mem_insert a _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton b))
    · exact (plane a b).add_mem (Submodule.subset_span (Set.mem_insert a _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton b)))

omit [Fintype I] [DecidableEq I] in
theorem plane_comm (a v : V) : plane a v = plane v a := by
  ext x
  rw [mem_plane, mem_plane, add_comm a v]
  tauto

omit [Fintype I] [DecidableEq I] in
theorem plane_shift (a v : V) : plane a (v + a) = plane a v := by
  have he : a + (v + a) = v := by rw [add_left_comm, add_self, add_zero]
  ext x
  rw [mem_plane, mem_plane, he, add_comm v a]
  tauto

omit [Fintype I] [DecidableEq I] in
theorem line_le_of_mem {a : V} {W : Submodule (ZMod 2) V} (ha : a ∈ W) : line a ≤ W := by
  intro x hx
  rcases mem_line.mp hx with rfl | rfl
  · exact W.zero_mem
  · exact ha

omit [Fintype I] [DecidableEq I] in
theorem line_le_plane_left (a v : V) : line a ≤ plane a v :=
  line_le_of_mem (mem_plane.mpr (Or.inr (Or.inl rfl)))

omit [Fintype I] [DecidableEq I] in
theorem line_le_plane_right (a v : V) : line v ≤ plane a v :=
  line_le_of_mem (mem_plane.mpr (Or.inr (Or.inr (Or.inl rfl))))

omit [Fintype I] [DecidableEq I] in
theorem inf_planes_eq_line {a v w : V} (hw : w ∉ plane a v) :
    plane a v ⊓ plane a w = line a := by
  apply le_antisymm
  · intro x hx
    have hxv : x ∈ plane a v := hx.1
    have hxw : x ∈ plane a w := hx.2
    apply mem_line.mpr
    rcases mem_plane.mp hxw with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hw hxv).elim
    · have h := (plane a v).add_mem (line_le_plane_left a v (mem_line.mpr (Or.inr rfl))) hxv
      rw [← add_assoc, add_self, zero_add] at h
      exact (hw h).elim
  · exact le_inf (line_le_plane_left a v) (line_le_plane_left a w)

omit [Fintype I] [DecidableEq I] in
theorem line_inf_plane_eq_bot {a v w : V} (ha : a ≠ 0)
    (hv : v ∉ line a) (hw : w ∉ plane a v) :
    line a ⊓ plane v w = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rcases mem_line.mp hx.1 with he | he
  · exact he
  · subst x
    exfalso
    rcases mem_plane.mp hx.2 with h | h | h | h
    · exact ha h
    · exact hv (mem_line.mpr (Or.inr h.symm))
    · exact hw (mem_plane.mpr (Or.inr (Or.inl h.symm)))
    · apply hw
      have he : v + a = w := by rw [h, ← add_assoc, add_self, zero_add]
      exact mem_plane.mpr (Or.inr (Or.inr (Or.inr (he.symm.trans (add_comm v a)))))

omit [Fintype I] [DecidableEq I] in
theorem shifted_line_inf_plane_eq_bot {a v w : V} (ha : a ≠ 0)
    (hv : v ∉ line a) (hw : w ∉ plane a v) :
    line a ⊓ plane (v + a) (w + a) = ⊥ := by
  apply line_inf_plane_eq_bot ha
  · intro h
    apply hv
    have hs := (line a).add_mem h (mem_line.mpr (Or.inr rfl))
    rwa [add_assoc, add_self, add_zero] at hs
  · rw [plane_shift]
    intro h
    apply hw
    have hs := (plane a v).add_mem h (line_le_plane_left a v (mem_line.mpr (Or.inr rfl)))
    rwa [add_assoc, add_self, add_zero] at hs

omit [Fintype I] [DecidableEq I] in
theorem independent_of_notMem_line {a v : V} (ha : a ≠ 0) (hv : v ∉ line a) :
    LinearIndependent (ZMod 2) ![a, v] :=
  independent_pair_of_distinct ha
    (fun he => hv (mem_line.mpr (Or.inl he))) (fun he => hv (mem_line.mpr (Or.inr he.symm)))

omit [Fintype I] [DecidableEq I] in
theorem weak_independent_pairs {a v w : V}
    (hv : v ∉ line a) (hw : w ∉ plane a v) :
    LinearIndependent (ZMod 2) ![v, w] ∧
      LinearIndependent (ZMod 2) ![v + a, w + a] := by
  have hv' : v ≠ 0 := fun h => hv (mem_line.mpr (Or.inl h))
  have ha' : v ≠ a := fun h => hv (mem_line.mpr (Or.inr h))
  have hw' : w ≠ 0 := fun h => hw (mem_plane.mpr (Or.inl h))
  have hwa : w ≠ a := fun h => hw (mem_plane.mpr (Or.inr (Or.inl h)))
  have hneq : v ≠ w := fun h => hw (mem_plane.mpr (Or.inr (Or.inr (Or.inl h.symm))))
  refine ⟨independent_pair_of_distinct hv' hw' hneq, independent_pair_of_distinct ?_ ?_ ?_⟩
  · intro h
    apply ha'
    calc
      v = (v + a) + a := by rw [add_assoc, add_self, add_zero]
      _ = a := by rw [h, zero_add]
  · intro h
    apply hwa
    calc
      w = (w + a) + a := by rw [add_assoc, add_self, add_zero]
      _ = a := by rw [h, zero_add]
  · exact fun h => hneq (add_right_cancel h)

omit [Fintype I] [DecidableEq I] in
theorem alternate_pred_pair {a v : V} (ha : a ≠ 0) (hv : v ∉ line a) :
    LinearIndependent (ZMod 2) ![v, v + a] := by
  apply independent_pair_of_distinct
  · exact fun he => hv (mem_line.mpr (Or.inl he))
  · intro he
    apply hv
    apply mem_line.mpr
    right
    calc
      v = (v + a) + a := by rw [add_assoc, add_self, add_zero]
      _ = a := by rw [he, zero_add]
  · intro he
    exact ha (add_left_cancel (show v + a = v + 0 by simpa only [add_zero] using he.symm))

omit [Fintype I] [DecidableEq I] in
theorem finrank_line_le (a : V) : Module.finrank (ZMod 2) (line a) ≤ 1 := by
  classical
  exact (finrank_span_le_card ({a} : Set V)).trans (by simp)

omit [Fintype I] [DecidableEq I] in
theorem finrank_plane_le (a v : V) : Module.finrank (ZMod 2) (plane a v) ≤ 2 := by
  classical
  refine (finrank_span_le_card ({a, v} : Set V)).trans ?_
  rw [Set.toFinset_insert, Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (by simp)

omit [DecidableEq I] in
theorem exists_outside_plane (hI : 3 ≤ Fintype.card I) (a v : V) : ∃ w, w ∉ plane a v := by
  classical
  by_contra! h
  have he : plane a v = ⊤ := eq_top_iff.mpr (fun w _ => h w)
  have hh := finrank_plane_le a v
  rw [he, finrank_top, Module.finrank_fintype_fun_eq_card] at hh
  omega

end Papers.LowTotalDegree.BCSHalting.BinaryBLRRows
