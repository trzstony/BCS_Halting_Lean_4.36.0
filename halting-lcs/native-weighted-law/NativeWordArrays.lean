import NativeWindowEnumeration

set_option linter.unusedSimpArgs false

/-! Explicit monomial arrays before imposing relators. Each word,
including the empty word, occurs once. The degree bound is fixed; the
generator count is unary since it is obtained from an explicit palette. -/

namespace HaltingLCS.NativeWordArrays

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Word := List ℕ
def encWord : Word ↪ List Bool := encList encNat

def arrayEnc {A : Type} (enc : A ↪ List Bool) : Array A ↪ List Bool where
  toFun a := encList enc a.toList
  inj' := by
    intro a b h
    exact Array.toList_inj.mp ((encList enc).injective h)

theorem toArray_polytime {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime List.toArray (encList enc) (arrayEnc enc) :=
  of_eq fun _ => rfl

def words (d n : ℕ) : List Word :=
  match d with
  | 0 => [[]]
  | d + 1 => [] :: (List.range n).flatMap fun i => (words d n).map (List.cons i)

theorem words_polytime (d : ℕ) :
    ComputableInPolyTime (words d) encUnary (encList encWord) := by
  induction d with
  | zero => exact const [[]]
  | succ d ih =>
    change ComputableInPolyTime
      (fun n => [] :: (List.range n).flatMap fun i => (words d n).map (List.cons i))
      encUnary (encList encWord)
    have hg : ComputableInPolyTime List.range encUnary (encList encNat) :=
      by simpa [Function.comp_def] using (map unary_to_binary).comp range
    have h : ComputableInPolyTime
        (fun p : ℕ × ℕ => (words d p.1).map (List.cons p.2))
        (encPair encUnary encNat) (encList encWord) := by
      refine mapWithInput (ih.comp (fst encUnary encNat)) ?_
      exact ((fst (encPair encUnary encNat) encWord).snd').cons'
        (snd (encPair encUnary encNat) encWord)
    exact (const []).cons' (flatMapWithInput hg h)

theorem mem_words (d n : ℕ) (w : Word) :
    w ∈ words d n ↔ w.length ≤ d ∧ ∀ a ∈ w, a < n := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons a r =>
      simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_range,
        List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff, ih]
      constructor
      · rintro ⟨b, hb, v, hv, rfl, rfl⟩
        exact ⟨hv.1, fun i hi => hi.elim (fun h => h ▸ hb) (hv.2 i)⟩
      · intro h
        exact ⟨a, h.2 _ (by simp), r, ⟨h.1, fun i hi => h.2 i (by simp [hi])⟩, rfl, rfl⟩

theorem words_nodup (d n : ℕ) : (words d n).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    simp only [words, List.nodup_cons]
    refine ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
    · simp
    · intro a _
      exact ih.map List.cons_injective
    · refine List.nodup_range.imp ?_
      intro a b hab w hw hz
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hw
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hz
      exact hab (List.cons.inj (hu.trans hv.symm)).1

def wordArray (d n : ℕ) : Array Word := (words d n).toArray

theorem wordArray_polytime (d : ℕ) :
    ComputableInPolyTime (wordArray d) encUnary (arrayEnc encWord) :=
  (toArray_polytime encWord).comp (words_polytime d)

@[simp] theorem toList_wordArray (d n : ℕ) : (wordArray d n).toList = words d n := by
  simp [wordArray]

theorem wordArray_exact (d n : ℕ) :
    (wordArray d n).toList.Nodup ∧
      ∀ w, w ∈ (wordArray d n).toList ↔ w.length ≤ d ∧ ∀ a ∈ w, a < n := by
  simp only [toList_wordArray]
  exact ⟨words_nodup d n, mem_words d n⟩

end HaltingLCS.NativeWordArrays

#print axioms HaltingLCS.NativeWordArrays.wordArray_polytime
#print axioms HaltingLCS.NativeWordArrays.wordArray_exact
