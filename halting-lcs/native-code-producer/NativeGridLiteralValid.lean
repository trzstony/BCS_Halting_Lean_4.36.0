import NativeGridLiteralWire

set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open Primrec

def validRow (r : WireRow) : Bool :=
  decide (r.1.1 = 0) && decide (r.2.1.1 = 1) && decide (r.2.2.1.1 = 2)

theorem validRow_rec : Primrec validRow :=
  Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (fst.comp fst) (const 0)).decide
    (Primrec.eq.comp (fst.comp (fst.comp snd)) (const 1)).decide)
    (Primrec.eq.comp (fst.comp (fst.comp (snd.comp snd))) (const 2)).decide

def validList (l : List WireRow) : Bool :=
  l.foldl (fun b r => b && validRow r) true

theorem validList_rec : Primrec validList :=
  list_foldl Primrec.id (const true) ((Primrec.and.comp (fst.comp snd)
    (validRow_rec.comp (snd.comp snd))).to₂)

theorem validList_iff (l : List WireRow) :
    validList l = true ↔ ∀ r ∈ l, r.1.1 = 0 ∧ r.2.1.1 = 1 ∧ r.2.2.1.1 = 2 := by
  have aux (b : Bool) : l.foldl (fun b r => b && validRow r) b = true ↔
      b = true ∧ ∀ r ∈ l, r.1.1 = 0 ∧ r.2.1.1 = 1 ∧ r.2.2.1.1 = 2 := by
    induction l generalizing b with
    | nil => simp
    | cons r l ih =>
      rw [List.foldl_cons, ih]
      simp only [Bool.and_eq_true, validRow, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ⟨⟨hb,⟨⟨h0,h1⟩,h2⟩⟩,hl⟩
        refine ⟨hb, ?_⟩
        intro a ha
        rcases ha with he | he
        · subst a
          exact ⟨h0,h1,h2⟩
        · exact hl a he
      · rintro ⟨hb,h⟩
        obtain ⟨h0,h1,h2⟩ := h r (.inl rfl)
        exact ⟨⟨hb,⟨⟨h0,h1⟩,h2⟩⟩,fun a ha => h a (.inr ha)⟩
  simpa [validList] using aux true

def validNonempty (l : List WireRow) : Bool :=
  validList l && decide (0 < l.length)

theorem validNonempty_rec : Primrec validNonempty :=
  Primrec.and.comp validList_rec (nat_lt.comp (const 0) list_length).decide

theorem validNonempty_iff (l : List WireRow) :
    validNonempty l = true ↔
      (∀ r ∈ l, r.1.1 = 0 ∧ r.2.1.1 = 1 ∧ r.2.2.1.1 = 2) ∧ 0 < l.length := by
  simp [validNonempty, validList_iff]

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.validNonempty_rec
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.validNonempty_iff
