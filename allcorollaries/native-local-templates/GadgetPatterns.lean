import GadgetTemplates

/-! Runtime extraction of the equality pattern from the actual numeric word,
not an oracle-supplied pattern. The bounded recursive key is a total bit-time
program even on input words that exceed the advertised manuscript bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeLocalTemplates

open Turing.MultiTapeTM ComputableInPolyTime

def firstIndex (w : List ℕ) (a : ℕ) : ℕ :=
  ((List.range w.length).find? fun j => w.getD j 0 == a).getD 0

theorem firstIndex_spec (w : List ℕ) (a : ℕ) (ha : a ∈ w) :
    firstIndex w a < w.length ∧ w.getD (firstIndex w a) 0 = a := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  let t (j : ℕ) : Bool := w.getD j 0 == a
  have ht : t i.val := by
    dsimp [t]
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact beq_iff_eq.mpr hi
  cases h : (List.range w.length).find? t with
  | none => exact ((List.find?_eq_none.mp h i.val (List.mem_range.mpr i.isLt)) ht).elim
  | some j =>
    have hz : firstIndex w a = j := by
      change ((List.range w.length).find? t).getD 0 = j
      rw [h]
      rfl
    have hj : t j := List.find?_some h
    rw [hz]
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), beq_iff_eq.mp hj⟩

def equalityPattern (w : List ℕ) : List ℕ := w.map (firstIndex w)

theorem equalityPattern_length (w : List ℕ) : (equalityPattern w).length = w.length := by
  simp [equalityPattern]

theorem equalityPattern_range (w : List ℕ) (j : ℕ) (hj : j ∈ equalityPattern w) :
    j < w.length := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  exact (firstIndex_spec w a ha).1

theorem equalityPattern_decodes (w : List ℕ) :
    (equalityPattern w).map (fun j => w.getD j 0) = w := by
  rw [equalityPattern, List.map_map]
  apply Eq.trans _ (List.map_id w)
  exact List.map_congr_left fun a ha => (firstIndex_spec w a ha).2

theorem equalityPattern_public_inj (w : List ℕ) (i j : ℕ)
    (hi : i ∈ equalityPattern w) (hj : j ∈ equalityPattern w)
    (heq : w.getD i 0 = w.getD j 0) : i = j := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  rw [(firstIndex_spec w a ha).2, (firstIndex_spec w b hb).2] at heq
  rw [heq]

abbrev encPlainWord : List ℕ ↪ List Bool := encList encNat

theorem firstIndex_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => firstIndex x.1 x.2)
      (encPair encPlainWord encNat) encUnary := by
  let ei := encPair encPlainWord encNat
  have h : ComputableInPolyTime (id : (List ℕ × ℕ) → (List ℕ × ℕ)) ei ei := id'
  have hr := range.comp ((length_list encNat).comp h.fst')
  have hx := fst ei encUnary
  have hj := snd ei encUnary
  have ha := hx.snd'
  have hw := listGetDWithInput hx.fst' hj 0
  exact optionGetDWithInput (findWithInput hr (hw.beq ha)) (const 0)

theorem equalityPattern_polytime :
    ComputableInPolyTime equalityPattern encPlainWord encPlainWord := by
  unfold equalityPattern
  exact mapWithInput id' (unary_to_binary.comp firstIndex_polytime)

def wordKeyCap : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | L + 1, w => if w.isEmpty then 0 else (Nat.pair (w.headD 0) (wordKeyCap L w.tail)) + 1

theorem wordKeyCap_exact (L : ℕ) (w : List ℕ) (h : w.length ≤ L) :
    wordKeyCap L w = wordKey w := by
  induction L generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [hw, wordKey, wordKeyCap]
  | succ L ih =>
    cases w with
    | nil => rfl
    | cons x w => simpa [wordKeyCap, wordKey] using ih w (by simpa using h)

theorem wordKeyCap_polytime (L : ℕ) :
    ComputableInPolyTime (wordKeyCap L) encPlainWord encNat := by
  induction L with
  | zero => exact const 0
  | succ L ih =>
    have hh : ComputableInPolyTime (fun w : List ℕ => w.headD 0) encPlainWord encNat := headD 0
    have hp := gadgetPair hh (ih.comp (listTail encNat))
    exact (listIsEmpty' encNat).ite (const 0) (binary_add' hp (const 1))

abbrev PlainWords := List (List ℕ × Weight)
abbrev PlainInput := PlainWords × List ℕ
def encPlainWeighted : (List ℕ × Weight) ↪ List Bool := encPair encPlainWord encMass
def encPlainInput : PlainInput ↪ List Bool := encPair (encList encPlainWeighted) encPlainWord

def prepareWord (L : ℕ) (x : List ℕ × Weight) : ℕ × (List ℕ × Weight) :=
  (wordKeyCap L (equalityPattern x.1),x)

def prepareSpecial (L : ℕ) (x : List ℕ) : ℕ × List ℕ :=
  (wordKeyCap L (equalityPattern x),x)

def preparePlain (L : ℕ) (x : PlainInput) : BoundedInput :=
  (x.1.map (prepareWord L),prepareSpecial L x.2)

theorem preparePlain_polytime (L : ℕ) :
    ComputableInPolyTime (preparePlain L) encPlainInput encBoundedInput := by
  have h : ComputableInPolyTime (id : PlainInput → PlainInput) encPlainInput encPlainInput := id'
  have hk := (wordKeyCap_polytime L).comp equalityPattern_polytime
  have hp : ComputableInPolyTime (prepareWord L) encPlainWeighted encTemplateInput :=
    (hk.comp (fst encPlainWord encMass)).prod id'
  have hs : ComputableInPolyTime (prepareSpecial L) encPlainWord encSpecial := hk.prod id'
  exact (mapWithInput h.fst' (hp.comp (snd encPlainInput encPlainWeighted))).prod (hs.comp h.snd')

def compilePlain (L : ℕ) (x : PlainInput) : WeightedRows :=
  compileBounded L (preparePlain L x)

theorem compilePlain_polytime (L : ℕ) :
    ComputableInPolyTime (compilePlain L) encPlainInput encWeightedRows :=
  (compileBounded_polytime L).comp (preparePlain_polytime L)

theorem raw_template_exact (L : ℕ) (w : List ℕ) (hw : w.length ≤ L) :
    evalLibrary (fixedLibrary L) (wordKeyCap L (equalityPattern w)) =
      templateRows (equalityPattern w) := by
  have hLen : (equalityPattern w).length ≤ L := (equalityPattern_length w).le.trans hw
  rw [wordKeyCap_exact L _ hLen]
  exact fixedLibrary_exact _ _ hLen fun j hj => (equalityPattern_range w j hj).trans_le hw

end HaltingLCS.NativeLocalTemplates
