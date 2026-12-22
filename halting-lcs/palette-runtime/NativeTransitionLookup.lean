import NormalizationWirePolyTime

/-! The native lookup used by the local verifier reads the actual framed
normalization rows; the typed table contains every state/read entry. -/

namespace HaltingLCS.NativeTransitionLookup

open Turing Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.MarkedReturn HaltingLCS.HardwiredInput HaltingLCS.NormalizationWirePolyTime

abbrev Action := ℕ × Address × SymbolCode
abbrev Table := List Row
abbrev Query := Table × Address × SymbolCode

def encAddress : Address ↪ List Bool := encPair encNat encNat
def encSymbol : SymbolCode ↪ List Bool := encPair encBool (encPair encNat encNat)
def encAction : Action ↪ List Bool := encPair encNat (encPair encAddress encSymbol)
def encMachineRow : Row ↪ List Bool := encPair encAddress (encPair encSymbol encAction)
def encTable : Table ↪ List Bool := encList encMachineRow
def encQuery : Query ↪ List Bool := encPair encTable (encPair encAddress encSymbol)

def test (q : Query) (r : Row) : Bool := decide (q.2.1 = r.1) && decide (q.2.2 = r.2.1)

def miss : Row := ((0, 0), (false, 0, 0), 0, (0, 0), (false, 0, 0))

def lookup (q : Query) : Action := (q.1.find? (test q)).getD miss |>.2.2

theorem lookup_polytime : ComputableInPolyTime lookup encQuery encAction := by
  let e := encPair encQuery encMachineRow
  have hq : ComputableInPolyTime (fun p : Query × Row => p.1) e encQuery := fst _ _
  have hr : ComputableInPolyTime (fun p : Query × Row => p.2) e encMachineRow := snd _ _
  have ht : ComputableInPolyTime (fun p : Query × Row => test p.1 p.2) e encBool :=
    bool_and' (decide_eq' hq.snd'.fst' hr.fst') (decide_eq' hq.snd'.snd' hr.snd'.fst')
  have hf := findWithInput (fst encTable (encPair encAddress encSymbol)) ht
  exact (optionGetDWithInput hf (const miss)).snd'.snd'

theorem lookup_eq_of_matches (rows : Table) (p : Address) (a : SymbolCode)
    (act : Action) (hex : (p, a, act) ∈ rows)
    (hunique : ∀ r ∈ rows, r.1 = p → r.2.1 = a → r.2.2 = act) :
    lookup (rows, p, a) = act := by
  induction rows with
  | nil => nomatch hex
  | cons r rows ih =>
    have eh : (p, a, act) = r ∨ (p, a, act) ∈ rows := List.mem_cons.mp hex
    by_cases hh : test (r :: rows, p, a) r = true
    · have hh' : p = r.1 ∧ a = r.2.1 := by
        simpa only [test, Bool.and_eq_true_iff, decide_eq_true_eq] using hh
      have ha := hunique r (List.mem_cons_self ..) hh'.1.symm hh'.2.symm
      simp only [lookup, List.find?_cons, hh, Option.getD_some, ha]
    · have hf : test (r :: rows, p, a) r = false := Bool.eq_false_of_not_eq_true hh
      have hr : (p, a, act) ∈ rows := eh.resolve_left (fun he => hh (by subst r; simp [test]))
      unfold lookup
      rw [List.find?_cons, hf]
      change lookup (rows, p, a) = act
      exact ih hr (fun s hs => hunique s (List.mem_cons_of_mem _ hs))

section TableCorrect

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def decodeState {nq : ℕ} (n : ℕ) (eq : Λ ≃ Fin nq) : Address → Option (Control n Λ)
  | (0, i) => if hi : i < n + 1 then some (writeInput ⟨i, hi⟩) else none
  | (1, i) => if hi : i < n + 1 then some (moveInput ⟨i, hi⟩) else none
  | (2, i) => if hi : i < nq then some (simulate false (eq.symm ⟨i, hi⟩)) else none
  | (3, i) => if hi : i < nq then some (simulate true (eq.symm ⟨i, hi⟩)) else none
  | (4, _) => some rewind
  | (5, _) => some returning
  | (6, _) => some accept
  | _ => none

omit [Inhabited Λ] in
theorem decodeState_code {n nq : ℕ} (eq : Λ ≃ Fin nq) (q : Control n Λ) :
    decodeState n eq (stateCode eq q) = some q := by
  rcases q with ⟨i,b⟩ | (⟨b,q⟩ | s)
  · cases b <;> simp [decodeState, stateCode, i.isLt, writeInput, moveInput]
  · cases b <;> simp [decodeState, stateCode, (eq q).isLt, simulate]
  · fin_cases s <;> rfl

omit [Inhabited Λ] in
theorem stateCode_injective {n nq : ℕ} (eq : Λ ≃ Fin nq) :
    Function.Injective (stateCode (n := n) eq) := by
  intro a b h
  exact Option.some.inj ((decodeState_code eq a).symm.trans
    ((congrArg (decodeState n eq) h).trans (decodeState_code eq b)))

omit [Inhabited Γ] in
theorem symbolCode_injective {ns : ℕ} (es : Γ ≃ Fin ns) : Function.Injective (symbolCode es) := by
  intro x y h
  exact Prod.ext (congrArg (fun a : SymbolCode => a.1) h) (Prod.ext
    (es.injective (Fin.ext (congrArg (fun a : SymbolCode => a.2.1) h)))
    (es.injective (Fin.ext (congrArg (fun a : SymbolCode => a.2.2) h))))

omit [Inhabited Λ] in
theorem mem_stable {nq : ℕ} (eq : Λ ≃ Fin nq) (q : (Bool × Λ) ⊕ Fin 3) :
    q ∈ stableStates eq := by
  rcases q with ⟨b,q⟩ | j
  · apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨eq q, List.mem_finRange _, ?_⟩
    cases b <;> simp
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)

omit [Inhabited Γ] in
theorem mem_physicalAlphabet {ns : ℕ} (es : Γ ≃ Fin ns) (a : Symbol Γ) :
    a ∈ physicalAlphabet es := by
  rcases a with ⟨b,c,d⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, by cases b <;> simp, ?_⟩
  exact List.mem_flatMap.mpr ⟨es c, List.mem_finRange _,
    List.mem_map.mpr ⟨es d, List.mem_finRange _, by simp⟩⟩

theorem rowOf_mem_actualTable {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (q : Control input.length Λ) (a : Symbol Γ) :
    rowOf M input eq es q a ∈ actualTable M input eq es := by
  unfold actualTable
  rcases q with ⟨i,b⟩ | q
  · by_cases hi : i.val < input.length
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨(input[i.val], i.val), List.mk_mem_zipIdx_iff_getElem?.mpr (by
        rw [List.getElem?_eq_getElem hi]), ?_⟩
      simp only [dite_eq_left hi]
      apply List.mem_flatMap.mpr
      refine ⟨a, mem_physicalAlphabet es a, ?_⟩
      cases b <;> simp [writeInput, moveInput]
    · have he : i = Fin.last input.length := Fin.ext (by
        simp only [Fin.val_last]
        have := i.isLt
        omega)
      subst i
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨a, mem_physicalAlphabet es a, ?_⟩
      cases b <;> simp [writeInput, moveInput]
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨q, mem_stable eq q,
      List.mem_map.mpr ⟨a, mem_physicalAlphabet es a, rfl⟩⟩

theorem actualTable_mem_rowOf {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (r : Row)
    (hr : r ∈ actualTable M input eq es) : ∃ q a, r = rowOf M input eq es q a := by
  unfold actualTable at hr
  rcases List.mem_append.mp hr with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,i⟩, hi, h⟩ := List.mem_flatMap.mp h
      have hin := (List.mem_zipIdx' hi).1
      simp only [dite_eq_left hin] at h
      obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · exact ⟨writeInput ⟨i, by omega⟩, a, h⟩
      · exact ⟨moveInput ⟨i, by omega⟩, a, h⟩
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h
      · exact ⟨writeInput (Fin.last input.length), a, h⟩
      · exact ⟨moveInput (Fin.last input.length), a, h⟩
  · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hq
    exact ⟨.inr q, a, ha.symm⟩

theorem rowOf_keys {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (q : Control input.length Λ) (a : Symbol Γ) :
    (rowOf M input eq es q a).1 = stateCode eq q ∧
      (rowOf M input eq es q a).2.1 = symbolCode es a := by
  unfold rowOf
  split <;> exact ⟨rfl, rfl⟩

theorem lookup_exact {nq ns : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (eq : Λ ≃ Fin nq) (es : Γ ≃ Fin ns) (q : Control input.length Λ) (a : Symbol Γ) :
    lookup (fixedSourceWire M eq es (input.map fun b => (es b).val),
      stateCode eq q, symbolCode es a) = (rowOf M input eq es q a).2.2 := by
  rw [fixedSourceWire_eq_actualTable]
  apply lookup_eq_of_matches
  · have hh := rowOf_mem_actualTable M input eq es q a
    have hkey := rowOf_keys M input eq es q a
    have he : (stateCode eq q, symbolCode es a, (rowOf M input eq es q a).2.2) =
        rowOf M input eq es q a := Prod.ext hkey.1.symm (Prod.ext hkey.2.symm rfl)
    rwa [he]
  · intro r hr hq ha
    obtain ⟨q', a', rfl⟩ := actualTable_mem_rowOf M input eq es r hr
    have hkey := rowOf_keys M input eq es q' a'
    rw [stateCode_injective eq (hkey.1.symm.trans hq),
      symbolCode_injective es (hkey.2.symm.trans ha)]

end TableCorrect
end HaltingLCS.NativeTransitionLookup

#print axioms HaltingLCS.NativeTransitionLookup.lookup_polytime
#print axioms HaltingLCS.NativeTransitionLookup.lookup_exact
