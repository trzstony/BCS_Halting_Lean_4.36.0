import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Dedup

set_option autoImplicit false

namespace HaltingLCS.NativeLocalTemplates

variable {A : Type} [DecidableEq A]

/-- The equality pattern uses the distinct labels of this particular
word, with repetitions retained in the pattern itself. Native numbering
may choose this small alphabet locally before adjoining a scope tag. -/
def alphabet (w : List A) : List A := w.dedup

theorem alphabet_nodup (w : List A) : (alphabet w).Nodup := List.nodup_dedup w

theorem alphabet_card_le (w : List A) : (alphabet w).length ≤ w.length :=
  w.dedup_sublist.length_le

def supportedEquiv (w : List A) : {a // a ∈ alphabet w} ≃ {a // a ∈ w.toFinset} :=
  Equiv.subtypeEquivRight (fun _ => List.mem_dedup.trans (Iff.symm List.mem_toFinset))

def numberEquiv (w : List A) : Fin (alphabet w).length ≃ {a // a ∈ w.toFinset} :=
  (List.Nodup.getEquiv (alphabet w) (alphabet_nodup w)).trans (supportedEquiv w)

def template (w : List A) : List (Fin (alphabet w).length) :=
  w.attach.map (fun a => (numberEquiv w).symm ⟨a.val, List.mem_toFinset.mpr a.property⟩)

theorem template_length (w : List A) : (template w).length = w.length := by
  simp [template]

theorem template_decodes (w : List A) :
    (template w).map (fun i => ((numberEquiv w) i).val) = w := by
  rw [template, List.map_map]
  have e : ((fun i => ((numberEquiv w) i).val) ∘ (fun a : {a // a ∈ w} =>
      (numberEquiv w).symm ⟨a.val, List.mem_toFinset.mpr a.property⟩)) = Subtype.val := by
    funext a
    simp
  rw [e]
  exact List.attach_map_subtype_val w

theorem template_uses_every_slot (w : List A) (j : Fin (alphabet w).length) :
    j ∈ template w := by
  let a := (numberEquiv w) j
  have ha : a.val ∈ w := List.mem_toFinset.mp a.property
  apply List.mem_map.mpr
  exact ⟨⟨a.val,ha⟩,List.mem_attach _ _,by change (numberEquiv w).symm a = j; simp [a]⟩

/-- A bound on the original word length gives the same independent
bound on both the template length and the number of names. -/
theorem template_fixed_bound (w : List A) (L : ℕ) (h : w.length ≤ L) :
    (alphabet w).length ≤ L ∧ (template w).length ≤ L :=
  ⟨(alphabet_card_le w).trans h, (template_length w).le.trans h⟩

end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.template_decodes
#print axioms HaltingLCS.NativeLocalTemplates.template_uses_every_slot
