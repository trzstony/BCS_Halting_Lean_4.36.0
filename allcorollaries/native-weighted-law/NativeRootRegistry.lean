import NativeLiteralFiveTemplates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

set_option maxHeartbeats 400000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true

/-! A canonical finite wire registry and signed occurrence-count interface.
Only names are deduplicated. The raw words, their repeated letters, their
signs, and their per-ticket rational weights are preserved. -/

namespace HaltingLCS.NativeRootRegistry

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLiteralFiveEmission HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBasisParametricFive HaltingLCS.LiteralTests

abbrev SignedRow := Row × Bool
abbrev PairLabels := List (Row × Bool)
abbrev Registry := List (Pair × PairLabels)
abbrev Input := ℕ × Row × List WeightedWord

def encPairKey : Pair ↪ List Bool := encPair encNat encNat
def encSigned : SignedRow ↪ List Bool := encPair encBits encBool
abbrev encSignedList : List SignedRow ↪ List Bool := encList encSigned
def encPairEntry : (Pair × PairLabels) ↪ List Bool := encPair encPairKey encSignedList
abbrev encRegistry : Registry ↪ List Bool := encList encPairEntry
abbrev encTickets : List WeightedWord ↪ List Bool := encList encWeightedWord
def encInput : Input ↪ List Bool := encPair encUnary (encPair encBits encTickets)

def rootLetter (q : Pair) (l : Letter) : List SignedRow :=
  l.1.elim
    (fun g => if (g.1,g.2.1) = q then [(g.2.2,l.2)] else [])
    (fun _ => [])

theorem rootLetter_polytime :
    ComputableInPolyTime (fun p : Pair × Letter => rootLetter p.1 p.2)
      (encPair encPairKey encLetter) encSignedList := by
  let e := encPair encPairKey encLetter
  have hn : ComputableInPolyTime (fun p : Pair × Letter => p.2.1)
      e (encSum encRoot encMatrix) := (snd encPairKey encLetter).fst'
  have hl : ComputableInPolyTime
      (fun p : (Pair × Letter) × (ℕ × ℕ × Row) =>
        if (p.2.1,p.2.2.1) = p.1.1 then [(p.2.2.2,p.1.2.2)] else [])
      (encPair e encRoot) encSignedList := by
    let h := fst e encRoot
    let a := snd e encRoot
    have hk : ComputableInPolyTime
        (fun p : (Pair × Letter) × (ℕ × ℕ × Row) => (p.2.1,p.2.2.1))
        (encPair e encRoot) encPairKey := a.fst'.prod a.snd'.fst'
    exact ite_decide (decide_eq' hk h.fst')
      ((a.snd'.snd'.prod h.snd'.snd').cons' (const [])) (const [])
  exact sumElimWithInput hn hl (const [])

def signedAt (q : Pair) (w : WireWord) : List SignedRow :=
  w.flatMap (rootLetter q)

theorem signedAt_polytime :
    ComputableInPolyTime (fun p : Pair × WireWord => signedAt p.1 p.2)
      (encPair encPairKey encWord) encSignedList := by
  let e := encPair encPairKey encWord
  exact flatMapWithInput (snd encPairKey encWord)
    (rootLetter_polytime.comp ((fst e encLetter).fst'.prod (snd e encLetter)))

theorem mem_signedAt {q : Pair} {w : WireWord} {a : Row} {s : Bool} :
    (a,s) ∈ signedAt q w ↔ (.inl (q.1,q.2,a),s) ∈ w := by
  constructor
  · rintro h
    obtain ⟨⟨name,b⟩, hw, ha⟩ := List.mem_flatMap.mp h
    cases name with
    | inr g => simp [rootLetter] at ha
    | inl g =>
      rcases g with ⟨i,j,v⟩
      by_cases hh : (i,j) = q
      · have he : (a,s) = (v,b) := by simpa only [rootLetter, Sum.elim_inl, ite_eq_left hh,
            List.mem_singleton] using ha
        have hi : i = q.1 := congrArg Prod.fst hh
        have hj : j = q.2 := congrArg Prod.snd hh
        have hv : a = v := congrArg Prod.fst he
        have hs : s = b := congrArg Prod.snd he
        have hfull : ((.inl (i,j,v),b) : Letter) = (.inl (q.1,q.2,a),s) :=
          Prod.ext (congrArg Sum.inl (Prod.ext hi (Prod.ext hj hv.symm))) hs.symm
        exact hfull ▸ hw
      · simp [rootLetter, hh] at ha
  · intro h
    refine List.mem_flatMap.mpr ⟨_, h, ?_⟩
    simp [rootLetter]

theorem signedAt_length (q : Pair) (w : WireWord) :
    (signedAt q w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    have h : (rootLetter q l).length ≤ 1 := by
      rcases l with ⟨g | g,b⟩
      · unfold rootLetter
        simp only [Sum.elim_inl]
        split <;> simp
      · simp [rootLetter]
    change (rootLetter q l ++ signedAt q w).length ≤ w.length + 1
    rw [List.length_append, Nat.add_comm w.length 1]
    exact Nat.add_le_add h ih

def occurrencesOf (q : Pair) (a : Row) (w : WireWord) : ℕ × ℕ :=
  ((signedAt q w).count (a,false), (signedAt q w).count (a,true))

theorem occurrencesOf_polytime :
    ComputableInPolyTime (fun p : Pair × Row × WireWord => occurrencesOf p.1 p.2.1 p.2.2)
      (encPair encPairKey (encPair encBits encWord)) (encPair encUnary encUnary) := by
  let e := encPair encPairKey (encPair encBits encWord)
  let hq := fst encPairKey (encPair encBits encWord)
  let ha := (snd encPairKey (encPair encBits encWord)).fst'
  let hw := (snd encPairKey (encPair encBits encWord)).snd'
  have hl := signedAt_polytime.comp (hq.prod hw)
  have hc (b : Bool) : ComputableInPolyTime
      (fun p : Pair × Row × WireWord => (signedAt p.1 p.2.2).count (p.2.1,b))
      e encUnary := countWithInput hl (ha.prod (const b))
  exact (hc false).prod (hc true)

theorem signedAt_count (q : Pair) (a : Row) (s : Bool) (w : WireWord) :
    (signedAt q w).count (a,s) = w.count (root q a s) := by
  have hstep (l : Letter) :
      (rootLetter q l).count (a,s) = if l = root q a s then 1 else 0 := by
    by_cases h : l = root q a s
    · subst l
      simp [rootLetter, root]
    · have hn : (a,s) ∉ rootLetter q l := by
        intro hm
        have hm' : (a,s) ∈ signedAt q [l] := by simpa [signedAt] using hm
        have hl := List.mem_singleton.mp (mem_signedAt.mp hm')
        exact h hl.symm
      rw [List.count_eq_zero_of_not_mem hn, ite_eq_right h]
  induction w with
  | nil => rfl
  | cons l w ih =>
    change (rootLetter q l ++ signedAt q w).count (a,s) = (l::w).count (root q a s)
    rw [List.count_append, hstep, ih, List.count_cons]
    simp [beq_iff_eq, Nat.add_comm]

theorem occurrencesOf_exact (q : Pair) (a : Row) (w : WireWord) :
    occurrencesOf q a w = (w.count (root q a false), w.count (root q a true)) :=
  Prod.ext (signedAt_count q a false w) (signedAt_count q a true w)

theorem occurrencesOf_self_comm (q : Pair) (a : Row) :
    occurrencesOf q a (literalComm (q,q) a a) = (2,2) := by
  rcases q with ⟨i,j⟩
  simp [occurrencesOf, literalComm, signedAt, rootLetter, root, List.count_cons]

def countAt (q : Pair) (a : Row) (w : WireWord) : ℕ :=
  (signedAt q w).countP fun l => decide (l.1 = a)

theorem countAt_polytime :
    ComputableInPolyTime (fun p : Pair × Row × WireWord => countAt p.1 p.2.1 p.2.2)
      (encPair encPairKey (encPair encBits encWord)) encUnary := by
  let e := encPair encPairKey (encPair encBits encWord)
  let hq := fst encPairKey (encPair encBits encWord)
  let ha := (snd encPairKey (encPair encBits encWord)).fst'
  let hw := (snd encPairKey (encPair encBits encWord)).snd'
  have hl := signedAt_polytime.comp (hq.prod hw)
  exact countPWithInput hl
    (decide_eq' (snd e encSigned).fst' (ha.comp (fst e encSigned)))

theorem countAt_eq_signed (q : Pair) (a : Row) (w : WireWord) :
    countAt q a w = (occurrencesOf q a w).1 + (occurrencesOf q a w).2 := by
  have h (xs : List SignedRow) :
      xs.countP (fun l => decide (l.1 = a)) = xs.count (a,false) + xs.count (a,true) := by
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      rcases l with ⟨x,b⟩
      by_cases hx : x = a <;> cases b <;>
        simp [List.countP_cons, List.count_cons, hx, ih] <;> omega
  exact h _

theorem countAt_le_length (q : Pair) (a : Row) (w : WireWord) :
    countAt q a w ≤ w.length :=
  (List.countP_le_length (l := signedAt q w)).trans (signedAt_length q w)

def rawRows (q : Pair) (ws : List WeightedWord) : List Row :=
  ws.flatMap fun t => (signedAt q t.1).map Prod.fst

theorem rawRows_polytime :
    ComputableInPolyTime (fun p : Pair × List WeightedWord => rawRows p.1 p.2)
      (encPair encPairKey encTickets) (encList encBits) := by
  let e := encPair encPairKey encTickets
  have hp : ComputableInPolyTime
      (fun p : (Pair × List WeightedWord) × WeightedWord => signedAt p.1.1 p.2.1)
      (encPair e encWeightedWord) encSignedList :=
    signedAt_polytime.comp ((fst e encWeightedWord).fst'.prod (snd e encWeightedWord).fst')
  exact flatMapWithInput (snd encPairKey encTickets)
    ((map (fst encBits encBool)).comp hp)

theorem mem_rawRows {q : Pair} {ws : List WeightedWord} {a : Row} :
    a ∈ rawRows q ws ↔ ∃ t ∈ ws, 0 < countAt q a t.1 := by
  simp only [rawRows, List.mem_flatMap, List.mem_map, countAt, List.countP_pos_iff,
    decide_eq_true_eq]

def distinct {A : Type} [DecidableEq A] (xs : List A) : List A :=
  xs.eraseDupsBy fun a b => decide (a = b)

theorem distinct_polytime {A X : Type} [DecidableEq A] {ex : X ↪ List Bool} {ea : A ↪ List Bool}
    {l : X → List A} (hl : ComputableInPolyTime l ex (encList ea)) :
    ComputableInPolyTime (fun x => distinct (l x)) ex (encList ea) :=
  eraseDupsByWithInput hl (decide_eq' (fst (encPair ex ea) ea).snd' (snd (encPair ex ea) ea))

@[simp] theorem mem_distinct {A : Type} [DecidableEq A] {xs : List A} {a : A} :
    a ∈ distinct xs ↔ a ∈ xs := List.mem_eraseDupsBy_eq

theorem distinct_nodup {A : Type} [DecidableEq A] (xs : List A) :
    (distinct xs).Nodup := List.nodup_eraseDupsBy_eq xs

def adjoined (q marker : Pair) (p : Input) : List Row :=
  one16 p.1 :: if q = marker then [p.2.1] else []

def adjoinedFlag (q marker : Pair) (p : Input) (a : Row) : Bool :=
  decide (a = one16 p.1 ∨ q = marker ∧ a = p.2.1)

@[simp] theorem mem_adjoined {q marker : Pair} {p : Input} {a : Row} :
    a ∈ adjoined q marker p ↔ adjoinedFlag q marker p a = true := by
  by_cases h : q = marker <;> simp [adjoined, adjoinedFlag, h]

def labelRows (q marker : Pair) (p : Input) : List Row :=
  distinct (rawRows q p.2.2 ++ adjoined q marker p)

def labels (q marker : Pair) (p : Input) : PairLabels :=
  (labelRows q marker p).map fun a => (a, adjoinedFlag q marker p a)

theorem mem_labelRows {q marker : Pair} {p : Input} {a : Row} :
    a ∈ labelRows q marker p ↔ (∃ t ∈ p.2.2, 0 < countAt q a t.1) ∨
      a = one16 p.1 ∨ q = marker ∧ a = p.2.1 := by
  simp only [labelRows, mem_distinct, List.mem_append, mem_rawRows, mem_adjoined,
    adjoinedFlag, decide_eq_true_eq]

theorem labels_rows (q marker : Pair) (p : Input) :
    (labels q marker p).map Prod.fst = labelRows q marker p := by
  simp [labels, List.map_map, Function.comp_def]

theorem mem_labels {q marker : Pair} {p : Input} {a : Row} {b : Bool} :
    (a,b) ∈ labels q marker p ↔ a ∈ labelRows q marker p ∧ b = adjoinedFlag q marker p a := by
  constructor
  · intro hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    cases h₁
    exact ⟨hv,h₂.symm⟩
  · rintro ⟨hm,rfl⟩
    exact List.mem_map.mpr ⟨a,hm,rfl⟩

theorem labels_nodup (q marker : Pair) (p : Input) :
    ((labels q marker p).map Prod.fst).Nodup := by
  rw [labels_rows]
  exact distinct_nodup _

abbrev LabelInput := Pair × Pair × Input
def encLabelInput : LabelInput ↪ List Bool := encPair encPairKey (encPair encPairKey encInput)

private theorem labelRows_polytime :
    ComputableInPolyTime (fun x : LabelInput => labelRows x.1 x.2.1 x.2.2)
      encLabelInput (encList encBits) := by
  let hq := fst encPairKey (encPair encPairKey encInput)
  let hm := (snd encPairKey (encPair encPairKey encInput)).fst'
  let hp := (snd encPairKey (encPair encPairKey encInput)).snd'
  have hone := one16_polytime.comp hp.fst'
  have hadj : ComputableInPolyTime (fun x : LabelInput => adjoined x.1 x.2.1 x.2.2)
      encLabelInput (encList encBits) :=
    hone.cons' (ite_decide (decide_eq' hq hm) (hp.snd'.fst'.cons' (const [])) (const []))
  have hraw := rawRows_polytime.comp (hq.prod hp.snd'.snd')
  exact distinct_polytime (listAppend' hraw hadj)

attribute [local irreducible] one16 rawRows labelRows

theorem labels_polytime :
    ComputableInPolyTime (fun x : LabelInput => labels x.1 x.2.1 x.2.2)
      encLabelInput encSignedList := by
  let e := encPair encLabelInput encBits
  let hh := fst encLabelInput encBits
  let hq := hh.fst'
  let hm := hh.snd'.fst'
  let hp := hh.snd'.snd'
  let ha := snd encLabelInput encBits
  have hone := one16_polytime.comp hp.fst'
  have hflag : ComputableInPolyTime
      (fun x : LabelInput × Row => adjoinedFlag x.1.1 x.1.2.1 x.1.2.2 x.2) e encBool := by
    simp only [adjoinedFlag, Bool.decide_or, Bool.decide_and]
    exact bool_or' (decide_eq' ha hone)
      (bool_and' (decide_eq' hq hm) (decide_eq' ha hp.snd'.fst'))
  exact mapWithInput labelRows_polytime (ha.prod hflag)

def registryFor (pairs : List Pair) (marker : Pair) (p : Input) : Registry :=
  (distinct pairs).map fun q => (q, labels q marker p)

theorem registryFor_polytime (pairs : List Pair) (marker : Pair) :
    ComputableInPolyTime (registryFor pairs marker) encInput encRegistry := by
  unfold registryFor
  apply mapConst (distinct pairs)
  intro q _
  exact (const q).prod (labels_polytime.comp ((const q).prod ((const marker).prod id')))

theorem registryFor_pairs (pairs : List Pair) (marker : Pair) (p : Input) :
    (registryFor pairs marker p).map Prod.fst = distinct pairs := by
  simp [registryFor, List.map_map, Function.comp_def]

theorem registryFor_distinct_pairs (pairs : List Pair) (marker : Pair) (p : Input) :
    ((registryFor pairs marker p).map Prod.fst).Nodup := by
  rw [registryFor_pairs]
  exact distinct_nodup _

theorem mem_registryFor {pairs : List Pair} {marker : Pair} {p : Input}
    {q : Pair} {rows : PairLabels} :
    (q,rows) ∈ registryFor pairs marker p ↔ q ∈ pairs ∧ rows = labels q marker p := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    have hq := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    cases hq
    exact ⟨mem_distinct.mp hx, hr.symm⟩
  · rintro ⟨hq,rfl⟩
    exact List.mem_map.mpr ⟨q, mem_distinct.mpr hq, rfl⟩

def pairCode {r : ℕ} {hr : 4 < r} (q : Root r hr) : Pair :=
  (indexWire r q.val.1, indexWire r q.val.2)

theorem pairCode_injective {r : ℕ} {hr : 4 < r} :
    Function.Injective (pairCode (r := r) (hr := hr)) := by
  intro a b h
  apply Subtype.ext
  exact Prod.ext ((indexWire_injective r) (congrArg Prod.fst h))
    ((indexWire_injective r) (congrArg Prod.snd h))

noncomputable def allPairs (r : ℕ) (hr : 4 < r) : List Pair :=
  (fixedList (Root r hr)).map pairCode

theorem mem_allPairs {r : ℕ} {hr : 4 < r} {p : Pair} :
    p ∈ allPairs r hr ↔ ∃ q : Root r hr, pairCode q = p := by
  constructor
  · intro hm
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
    exact ⟨q,hq⟩
  · rintro ⟨q,rfl⟩
    exact List.mem_map_of_mem (mem_fixedList q)

theorem allPairs_length (r : ℕ) (hr : 4 < r) :
    (allPairs r hr).length = Fintype.card (Root r hr) := by
  simp only [allPairs, fixedList, List.length_map, List.length_ofFn]

theorem allPairs_nodup (r : ℕ) (hr : 4 < r) : (allPairs r hr).Nodup := by
  unfold allPairs fixedList
  exact (List.nodup_ofFn.mpr (Fintype.equivFin (Root r hr)).symm.injective).map pairCode_injective

theorem registryFor_allPairs_count (r : ℕ) (hr : 4 < r) (marker : Pair) (p : Input) :
    (registryFor (allPairs r hr) marker p).length = Fintype.card (Root r hr) := by
  have h : (distinct (allPairs r hr)).toFinset = (allPairs r hr).toFinset := by
    ext a
    simp only [List.mem_toFinset, mem_distinct]
  rw [registryFor, List.length_map, ← List.toFinset_card_of_nodup (distinct_nodup _), h,
    List.toFinset_card_of_nodup (allPairs_nodup r hr), allPairs_length]

end HaltingLCS.NativeRootRegistry

#print axioms HaltingLCS.NativeRootRegistry.registryFor_polytime
#print axioms HaltingLCS.NativeRootRegistry.mem_signedAt
#print axioms HaltingLCS.NativeRootRegistry.occurrencesOf_polytime
#print axioms HaltingLCS.NativeRootRegistry.countAt_eq_signed
#print axioms HaltingLCS.NativeRootRegistry.mem_labelRows
#print axioms HaltingLCS.NativeRootRegistry.registryFor_distinct_pairs
#print axioms HaltingLCS.NativeRootRegistry.registryFor_allPairs_count
#print axioms HaltingLCS.NativeRootRegistry.occurrencesOf_exact
