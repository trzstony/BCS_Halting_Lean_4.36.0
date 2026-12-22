import GadgetEnumeration

/-! The local compiled row occurrences and their three-variable packets are
natural under an alphabet equivalence, including every chain position. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HaltingLCS.NativeLocalTemplates

open Finset Papers.LowTotalDegree.BCSHalting BaseSlofstraCompiler
open HaltingLCS.LocalWord

variable {A B X Y V W C D : Type}

def niceEquiv (e : V ≃ W) (f : C ≃ D) : NiceVar V C ≃ NiceVar W D :=
  (niceShape V C).symm.trans
    ((e.sumCongr (e.sumCongr (e.sumCongr (e.sumCongr ((Equiv.refl Unit).sumCongr f))))).trans
      (niceShape W D))

@[simp] theorem niceEquiv_old (e : V ≃ W) (f : C ≃ D) (v : V) :
    niceEquiv e f (.old v) = .old (e v) := rfl

def sixEquiv (e : V ≃ W) (f : C ≃ D) : SixVar V C ≃ SixVar W D :=
  (sixShape V C).symm.trans
    ((e.sumCongr (f.prodCongr (Equiv.refl (Fin 7)))).trans (sixShape W D))

@[simp] theorem sixEquiv_old (e : V ≃ W) (f : C ≃ D) (v : V) :
    sixEquiv e f (.old v) = .old (e v) := rfl

def finalVarEquiv (e : V ≃ W) (f : C ≃ D) : FinalVar V C ≃ FinalVar W D :=
  sixEquiv (niceEquiv e f) (e.sumCongr f)

def finalRowEquiv (g : X ≃ Y) (e : V ≃ W) (f : C ≃ D) :
    FinalRow X V C ≃ FinalRow Y W D :=
  (g.sumCongr (e.sumCongr (e.sumCongr f))).sumCongr
    ((e.sumCongr f).prodCongr (Equiv.refl (Fin 6)))

def mapConjugacy (f : V → W) (c : Conjugacy V) : Conjugacy W :=
  ⟨f c.conjugator, f c.source, f c.target⟩

theorem niceConjugacy_natural (e : V ≃ W) (f : C ≃ D)
    (c : C → Conjugacy V) (d : D → Conjugacy W)
    (h : ∀ k, mapConjugacy e (c k) = d (f k)) (i : V ⊕ C) :
    mapConjugacy (niceEquiv e f) (niceConjugacy c i) =
      niceConjugacy d ((e.sumCongr f) i) := by
  cases i with
  | inl v => rfl
  | inr k =>
    have hk := (h k).symm
    change mapConjugacy (niceEquiv e f) (niceConjugacy c (.inr k)) =
      ⟨.w (d (f k)).conjugator, .y (d (f k)).source, .z (d (f k)).target⟩
    rw [hk]
    rfl

theorem packet_compile_natural (g : X ≃ Y) (e : V ≃ W) (f : C ≃ D)
    (p : X → Packet V) (q : Y → Packet W)
    (c : C → Conjugacy V) (d : D → Conjugacy W)
    (hp : ∀ x, packetMap e (p x) = q (g x))
    (hc : ∀ k, mapConjugacy e (c k) = d (f k))
    (r : FinalRow X V C) :
    packetMap (finalVarEquiv e f) (compilePacket p c r) =
      compilePacket q d (finalRowEquiv g e f r) := by
  rcases r with ((x | (v | v | k)) | ⟨i,j⟩)
  · change _ = packetMap (fun v => SixVar.old (NiceVar.old v)) (q (g x))
    rw [← hp x]
    rfl
  · rfl
  · rfl
  · change _ = packetMap SixVar.old (packet (niceExtra d (.inr (.inr (f k)))) false)
    have hk := (hc k).symm
    simp only [niceExtra, packet, packetMap]
    rw [hk]
    rfl
  · change _ = packet (sixExtra (niceConjugacy d) ((e.sumCongr f) i,j)) false
    rw [compilePacket, sixExtra, sixExtra, ← niceConjugacy_natural e f c d hc i]
    fin_cases j <;> rfl

variable {n m : ℕ}

def posEquiv (h : n = m) : InnerPos n ≃ InnerPos m := h ▸ Equiv.refl _

def varEquiv (e : A ≃ B) (h : n = m) : LocalWord.Var A n ≃ LocalWord.Var B m :=
  (wordShape A n).symm.trans
    ((e.sumCongr (e.sumCongr ((e.prodCongr e).sumCongr ((Equiv.refl Unit).sumCongr
      ((Equiv.refl Bool).sumCongr (e.sumCongr ((Equiv.refl Bool).prodCongr (posEquiv h)))))))).trans
      (wordShape B m))

def conditionEquiv (e : A ≃ B) (h : n = m) : ConjIdx A n ≃ ConjIdx B m :=
  e.sumCongr ((e.prodCongr (Equiv.refl Bool)).sumCongr
    ((Equiv.refl Bool).prodCongr (finCongr h)))

def wordVarEquiv (e : A ≃ B) (h : n = m) : LVar A n ≃ LVar B m :=
  finalVarEquiv (varEquiv e h) (conditionEquiv e h)

def wordRowEquiv (e : A ≃ B) (h : n = m) : LRow A n ≃ LRow B m :=
  finalRowEquiv (e.prodCongr e) (varEquiv e h) (conditionEquiv e h)

theorem atPosition_natural (e : A ≃ B) (h : n = m) (b : Bool) (i : Fin (n+1)) :
    varEquiv e h (atPosition n b i) =
      atPosition m b (i.cast (congrArg (·+1) h)) := by
  subst m
  have hc : i.cast (congrArg (·+1) (rfl : n = n)) = i := Fin.ext rfl
  rw [hc]
  unfold atPosition
  split <;> rfl

theorem conditions_natural (e : A ≃ B) (u : List A) (v : List B)
    (h : u.length = v.length) (he : ∀ i : Fin u.length, e (u.get i) = v.get (i.cast h))
    (k : ConjIdx A u.length) :
    mapConjugacy (varEquiv e h) (conditions u k) = conditions v (conditionEquiv e h k) := by
  rcases k with (a | (⟨a,b⟩ | ⟨b,i⟩))
  · rfl
  · cases b <;> rfl
  · change _ = Conjugacy.mk (LocalWord.Var.x (v.get (i.cast h)))
      (atPosition v.length b (i.cast h).succ) (atPosition v.length b (i.cast h).castSucc)
    have hs : i.succ.cast (congrArg (·+1) h) = (i.cast h).succ := Fin.ext rfl
    have ht : i.castSucc.cast (congrArg (·+1) h) = (i.cast h).castSucc := Fin.ext rfl
    change Conjugacy.mk (LocalWord.Var.x (e (u.get i))) (varEquiv e h (atPosition u.length b i.succ))
      (varEquiv e h (atPosition u.length b i.castSucc)) = _
    rw [he i, atPosition_natural, atPosition_natural, hs, ht]

theorem wordPacket_natural (e : A ≃ B) (u : List A) (v : List B)
    (h : u.length = v.length) (he : ∀ i : Fin u.length, e (u.get i) = v.get (i.cast h))
    (r : LRow A u.length) :
    packetMap (wordVarEquiv e h) (wordPacket u r) = wordPacket v (wordRowEquiv e h r) :=
  packet_compile_natural (e.prodCongr e) (varEquiv e h) (conditionEquiv e h)
    _ _ _ _ (fun _ => rfl) (conditions_natural e u v h he) r

theorem map_get_of_eq (e : A ≃ B) (u : List A) (v : List B) (h : u.map e = v)
    (hl : u.length = v.length) (i : Fin u.length) : e (u.get i) = v.get (i.cast hl) := by
  subst v
  simp

theorem words_length_eq (e : A ≃ B) {u : List A} {v : List B} (h : u.map e = v) :
    u.length = v.length := by simpa using congrArg List.length h

local instance relabelConjDecEq [DecidableEq A] (l : ℕ) : DecidableEq (ConjIdx A l) :=
  inferInstanceAs (DecidableEq (A ⊕ ((A × Bool) ⊕ (Bool × Fin l))))

theorem wordLayout_natural [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (u : List A) (v : List B) (h : u.map e = v) (r : LRow A u.length) :
    ((LocalWord.layout u).support r).map (wordVarEquiv e (words_length_eq e h)).toEmbedding =
      (LocalWord.layout v).support (wordRowEquiv e (words_length_eq e h) r) := by
  rw [← wordPacket_support, ← wordPacket_support, ← packetMap_vars]
  exact congrArg packetVars (wordPacket_natural e u v (words_length_eq e h)
    (map_get_of_eq e u v h (words_length_eq e h)) r)

@[simp] theorem wordLayout_rhs_natural [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (u : List A) (v : List B) (h : u.length = v.length) (r : LRow A u.length) :
    (LocalWord.layout v).rhs (wordRowEquiv e h r) = (LocalWord.layout u).rhs r := by
  rw [LocalWord.row_rhs, LocalWord.row_rhs]

@[simp] theorem wordVarEquiv_publicName (e : A ≃ B) (u : List A) (v : List B)
    (h : u.length = v.length) (i : A) :
    wordVarEquiv e h (LocalWord.publicName u i) = LocalWord.publicName v (e i) := rfl

theorem wordVarEquiv_readPublic (e : A ≃ B) (u : List A) (v : List B)
    (h : u.length = v.length) (x : LVar A u.length) :
    LocalWord.readPublic v (wordVarEquiv e h x) = (LocalWord.readPublic u x).map e := by
  cases x with
  | aux _ _ => rfl
  | old x =>
    cases x with
    | old x => cases x <;> rfl
    | _ => rfl

noncomputable def supportAlphabetEquiv [DecidableEq A] [DecidableEq B]
    (f : A → B) (p : List A) (q : List B) (h : p.map f = q)
    (hi : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) : Names p ≃ Names q :=
  Equiv.ofBijective (fun x => ⟨f x.val, List.mem_toFinset.mpr (by
    rw [← h]
    exact List.mem_map.mpr ⟨x.val, List.mem_toFinset.mp x.property, rfl⟩)⟩) (by
      constructor
      · intro i j hij
        apply Subtype.ext
        exact hi _ _ (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property)
          (congrArg Subtype.val hij)
      · intro j
        have hj : j.val ∈ p.map f := by rw [h]; exact List.mem_toFinset.mp j.property
        obtain ⟨i, hi', he⟩ := List.mem_map.mp hj
        exact ⟨⟨i, List.mem_toFinset.mpr hi'⟩, Subtype.ext he⟩)

@[simp] theorem supportAlphabetEquiv_val [DecidableEq A] [DecidableEq B]
    (f : A → B) (p : List A) (q : List B) (h : p.map f = q)
    (hi : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) (i : Names p) :
    (supportAlphabetEquiv f p q h hi i).val = f i.val := rfl

theorem supportedWord_map [DecidableEq A] [DecidableEq B]
    (f : A → B) (p : List A) (q : List B) (h : p.map f = q)
    (hi : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) :
    (supportedWord p).map (supportAlphabetEquiv f p q h hi) = supportedWord q := by
  apply List.map_injective_iff.mpr (Subtype.val_injective : Function.Injective (Subtype.val : Names q → B))
  rw [List.map_map, supportedWord_labels]
  change (supportedWord p).map (fun i => f i.val) = q
  calc
    _ = ((supportedWord p).map Subtype.val).map f := List.map_map.symm
    _ = q := (congrArg (List.map f) (supportedWord_labels p)).trans h


/-- Reindex a bounded position pattern directly by the literal source alphabet:
its decoded numeric word is a common image, so no arbitrary inverse of the
whole numeric name encoding is needed. -/
noncomputable def supportAlphabetEquivOfCode [DecidableEq A] [DecidableEq B]
    (p : List A) (q : List B) (f : A → ℕ) (g : B → ℕ) (h : p.map f = q.map g)
    (hf : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) (hg : Function.Injective g) :
    Names p ≃ Names q :=
  (supportAlphabetEquiv f p (q.map g) h hf).trans
    (supportAlphabetEquiv g q (q.map g) rfl (fun _ _ _ _ hij => hg hij)).symm

theorem supportAlphabetEquivOfCode_val [DecidableEq A] [DecidableEq B]
    (p : List A) (q : List B) (f : A → ℕ) (g : B → ℕ) (h : p.map f = q.map g)
    (hf : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) (hg : Function.Injective g)
    (i : Names p) : g (supportAlphabetEquivOfCode p q f g h hf hg i).val = f i.val := by
  let E := supportAlphabetEquiv g q (q.map g) rfl (fun _ _ _ _ hij => hg hij)
  have hh : E (supportAlphabetEquivOfCode p q f g h hf hg i) =
      supportAlphabetEquiv f p (q.map g) h hf i := by
    exact E.apply_symm_apply _
  exact congrArg Subtype.val hh

theorem supportedWord_code_map [DecidableEq A] [DecidableEq B]
    (p : List A) (q : List B) (f : A → ℕ) (g : B → ℕ) (h : p.map f = q.map g)
    (hf : ∀ i j, i ∈ p → j ∈ p → f i = f j → i = j) (hg : Function.Injective g) :
    (supportedWord p).map (supportAlphabetEquivOfCode p q f g h hf hg) = supportedWord q := by
  let E := supportAlphabetEquiv g q (q.map g) rfl (fun _ _ _ _ hij => hg hij)
  apply List.map_injective_iff.mpr E.injective
  rw [List.map_map]
  have hh : (⇑E ∘ ⇑(supportAlphabetEquivOfCode p q f g h hf hg)) =
      ⇑(supportAlphabetEquiv f p (q.map g) h hf) := by
    funext i
    exact E.apply_symm_apply _
  rw [hh, supportedWord_map f p (q.map g) h hf]
  exact (supportedWord_map g q (q.map g) rfl (fun _ _ _ _ hij => hg hij)).symm

end HaltingLCS.NativeLocalTemplates

#print axioms HaltingLCS.NativeLocalTemplates.wordLayout_natural
#print axioms HaltingLCS.NativeLocalTemplates.wordVarEquiv_readPublic
#print axioms HaltingLCS.NativeLocalTemplates.supportedWord_map

#print axioms HaltingLCS.NativeLocalTemplates.supportedWord_code_map
