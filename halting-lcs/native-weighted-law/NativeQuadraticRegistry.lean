import NativeRootRegistry
import NativeQuadraticFiveTemplates

namespace HaltingLCS.NativeQuadraticRegistry
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeLiteralFiveEmission (Pair WeightedWord)
open HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeRootRegistry (Input PairLabels Registry encPairKey encSignedList encInput encRegistry
  rawRows countAt distinct rawRows_polytime distinct_polytime mem_distinct mem_rawRows distinct_nodup)
open HaltingLCS.NativeQuadraticFiveEmission (one4 one4_polytime)

def adjoined (q marker : Pair) (p : Input) : List Row :=
  one4 p.1 :: if q = marker then [p.2.1] else []

def adjoinedFlag (q marker : Pair) (p : Input) (a : Row) : Bool :=
  decide (a = one4 p.1 ∨ q = marker ∧ a = p.2.1)

@[simp] theorem mem_adjoined {q marker : Pair} {p : Input} {a : Row} :
    a ∈ adjoined q marker p ↔ adjoinedFlag q marker p a = true := by
  by_cases h : q = marker <;> simp [adjoined, adjoinedFlag, h]

def labelRows (q marker : Pair) (p : Input) : List Row :=
  distinct (rawRows q p.2.2 ++ adjoined q marker p)

def labels (q marker : Pair) (p : Input) : PairLabels :=
  (labelRows q marker p).map fun a => (a, adjoinedFlag q marker p a)

theorem mem_labelRows {q marker : Pair} {p : Input} {a : Row} :
    a ∈ labelRows q marker p ↔ (∃ t ∈ p.2.2, 0 < countAt q a t.1) ∨
      a = one4 p.1 ∨ q = marker ∧ a = p.2.1 := by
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
  have hone := one4_polytime.comp hp.fst'
  have hadj : ComputableInPolyTime (fun x : LabelInput => adjoined x.1 x.2.1 x.2.2)
      encLabelInput (encList encBits) :=
    hone.cons' (ite_decide (decide_eq' hq hm) (hp.snd'.fst'.cons' (const [])) (const []))
  have hraw := rawRows_polytime.comp (hq.prod hp.snd'.snd')
  exact distinct_polytime (listAppend' hraw hadj)

attribute [local irreducible] one4 rawRows labelRows

theorem labels_polytime :
    ComputableInPolyTime (fun x : LabelInput => labels x.1 x.2.1 x.2.2)
      encLabelInput encSignedList := by
  let e := encPair encLabelInput encBits
  let hh := fst encLabelInput encBits
  let hq := hh.fst'
  let hm := hh.snd'.fst'
  let hp := hh.snd'.snd'
  let ha := snd encLabelInput encBits
  have hone := one4_polytime.comp hp.fst'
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


end HaltingLCS.NativeQuadraticRegistry
