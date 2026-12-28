import NativeRevisionGroupCompactWire
import NativeRevisionGroupRE

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeRevisionGroupCompactWire
open NativeRevisionGroupSplit
variable {A G : Type} [DecidableEq A] [Group G]

def ordinal (z : EncodedInput A) (a : A) : ℕ := (inventory z).idxOf a

theorem ordinal_lt (z : EncodedInput A) {a : A} (h : a ∈ inventory z) :
    ordinal z a < (inventory z).length := List.idxOf_lt_length_iff.mpr h

theorem ordinal_inj (z : EncodedInput A) {a b : A}
    (ha : a ∈ inventory z) (hb : b ∈ inventory z)
    (h : ordinal z a = ordinal z b) : a = b := by
  have h1 : (inventory z)[ordinal z a]? = some a := by
    rw [List.getElem?_eq_getElem (ordinal_lt z ha)]; simp [ordinal, List.getElem_idxOf]
  have h2 : (inventory z)[ordinal z b]? = some b := by
    rw [List.getElem?_eq_getElem (ordinal_lt z hb)]; simp [ordinal, List.getElem_idxOf]
  rw [h,h2] at h1
  exact (Option.some.inj h1).symm

theorem rel_mem (z : EncodedInput A) (i : Fin z.1.length) (a : A × Bool)
    (ha : a ∈ (z.1.get i).1) : a.1 ∈ inventory z := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨z.1.get i,List.get_mem _ _,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

theorem marker_mem (z : EncodedInput A) (a : A × Bool) (ha : a ∈ z.2) :
    a.1 ∈ inventory z :=
  List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem compact_rel (z : EncodedInput A) (i : Fin z.1.length) :
    word (inventory z,(z.1.get i).1) ∈ (compact z).2.1 :=
  List.mem_map.mpr ⟨z.1.get i,List.get_mem _ _,rfl⟩

theorem compact_valid (z : EncodedInput A) (hR : ∀ i : Fin z.1.length, (z.1.get i).1.length ≤ 5)
    (hM : ∃ a, z.2 = [(a,false)]) : WireValid 5 (compact z) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    subst r
    refine ⟨by simpa [word] using hR i,?_⟩
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ordinal_lt z (rel_mem z i a ha)
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact ordinal_lt z (marker_mem z a ha)
  · obtain ⟨a,ha⟩ := hM
    exact ⟨ordinal z a, by simp [compact, word,ha,letter,ordinal]⟩

theorem ev_rename {B : Type} (f : A → B) (u : B → G) (w : Word A) :
    ev u (w.map (fun l => (f l.1,l.2))) = ev (u ∘ f) w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ev,NativeRevisionGroupSplit.letter,ih,Function.comp_def]

end HaltingLCS.NativeRevisionGroupCompactWire
