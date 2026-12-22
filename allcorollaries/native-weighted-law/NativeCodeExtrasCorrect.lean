import NativeCodeExtras

set_option maxHeartbeats 550000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false

/-! Exact occurrence semantics of the native Section 3 additive completion.
An occurrence is identified by its typed tag, even if two emitted words agree. -/

namespace HaltingLCS.NativeCodeExtras

open Papers.LowTotalDegree.BCSHalting
open HaltingLCSCodeNamedPresentation (ExtraIndex Generator LongName)
open HaltingLCS.NativeBinarySelection (rowVec rowVec_getElem rowVec_zero_iff bitValue)
open HaltingLCS.NativeCoefficientRows (Row)
open scoped BigOperators

abbrev Widths (p : Input) : Prop := ∀ r ∈ p.2, r.length = p.1

def labels (p : Input) (g : Fin p.2.length) : CVYBase.Binary p.1 :=
  rowVec p.1 (p.2.get g)

theorem rowAt_get (p : Input) (g : Fin p.2.length) : rowAt p g.val = p.2.get g :=
  List.getD_eq_getElem p.2 [] g.isLt

private theorem bool_count_sum (r : Row) :
    (r.map fun b => if b then (1 : ℕ) else 0).sum = r.count true := by
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> simp [List.count_cons, ih, Nat.add_comm]

theorem rowVec_weight {n : ℕ} {r : Row} (h : r.length = n) :
    CVYBase.weight (rowVec n r) = r.count true := by
  let b : Fin n → Bool := fun i => r.getD i.val false
  have hList : List.ofFn b = r := by
    apply List.ext_getElem (by simpa using h.symm)
    intro i hi hr
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem r false hr
  calc
    CVYBase.weight (rowVec n r) = ∑ i : Fin n, if b i then 1 else 0 := by
      rw [CVYBase.weight, CVYBase.support, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      change (if bitValue (b i) ≠ 0 then (1 : ℕ) else 0) = _
      cases hb : b i <;> simp [hb, bitValue]
    _ = (List.ofFn (fun i => if b i then (1 : ℕ) else 0)).sum := by rw [List.sum_ofFn]
    _ = r.count true := by
      rw [show (fun i => if b i then (1 : ℕ) else 0) = (fun x : Bool => if x then 1 else 0) ∘ b
        by rfl, ← List.map_ofFn, hList, bool_count_sum]

theorem weightAt_exact {p : Input} (hw : Widths p) (g : Fin p.2.length) :
    weightAt p g.val = CVYBase.weight (labels p g) := by
  rw [weightAt, rowAt_get, labels, rowVec_weight (hw _ (List.get_mem _ _))]

private theorem singleIndex_val {n : ℕ} {r : Row} (hr : r.length = n)
    (h : CVYBase.weight (rowVec n r) = 1) :
    (HaltingLCSCodeNamedPresentation.singleIndex (rowVec n r) h).val = r.idxOf true := by
  have hc : r.count true = 1 := (rowVec_weight hr).symm.trans h
  have hj : r.idxOf true < r.length :=
    List.idxOf_lt_length_iff.mpr (List.count_pos_iff.mp (by rw [hc]; exact Nat.one_pos))
  let j : Fin n := ⟨r.idxOf true, hr ▸ hj⟩
  have hone : rowVec n r j = 1 := by
    rw [rowVec_getElem hr]
    change bitValue (r[r.idxOf true]'hj) = 1
    simp only [List.getElem_idxOf, HaltingLCS.NativeBinarySelection.bitValue_true]
  let i := HaltingLCSCodeNamedPresentation.singleIndex (rowVec n r) h
  have hi : CVYBase.standard i j = 1 :=
    (congrFun (HaltingLCSCodeNamedPresentation.singleIndex_spec (rowVec n r) h) j).trans hone
  have he : j = i := by
    by_contra hne
    exact zero_ne_one ((CVYBase.standard_apply_other hne).symm.trans hi)
  exact congrArg Fin.val he.symm

def keyOf (p : Input) : ExtraIndex (labels p) → Key
  | .square i => squareKey i.val
  | .commute i j => commuteKey i.val j.val
  | .anchor g => anchorKey g.val.val
  | .step g i => stepKey g.val.val i.val
  | .finish g => finishKey g.val

def genOf (p : Input) : Generator (labels p) → Gen
  | .original g => original g.val
  | .basis i => basis i.val
  | .auxiliary g j => auxiliary g.val.val j.val

def encodedExtraWord (p : Input) (i : ExtraIndex (labels p)) : Word :=
  (HaltingLCSCodeNamedPresentation.extraWord (labels p) i).map (fun a => (genOf p a.1,a.2))

theorem keyOf_injective (p : Input) : Function.Injective (keyOf p) := by
  intro a b he
  cases a <;> cases b <;>
    first
    | exact congrArg ExtraIndex.square (Fin.ext (congrArg (fun k : Key => k.2.1) he))
    | exact congrArg₂ ExtraIndex.commute (Fin.ext (congrArg (fun k : Key => k.2.1) he))
        (Fin.ext (congrArg (fun k : Key => k.2.2) he))
    | exact congrArg ExtraIndex.anchor (Subtype.ext (Fin.ext (congrArg (fun k : Key => k.2.1) he)))
    | exact congrArg₂ ExtraIndex.step (Subtype.ext (Fin.ext (congrArg (fun k : Key => k.2.1) he)))
        (Fin.ext (congrArg (fun k : Key => k.2.2) he))
    | exact congrArg ExtraIndex.finish (Fin.ext (congrArg (fun k : Key => k.2.1) he))
    | simp [keyOf, squareKey, commuteKey, anchorKey, stepKey, finishKey] at he

private theorem extraKey_mem_cases (p : Input) (k : Key) :
    k ∈ extraKeys p ↔
      (∃ i ∈ slots p, squareKey i = k) ∨
      (∃ i ∈ slots p, ∃ j ∈ slots p, commuteKey i j = k) ∨
      (∃ g ∈ longTags p, anchorKey g = k) ∨
      (∃ g ∈ longTags p, ∃ i ∈ slots p, stepKey g i = k) ∨
      (∃ g ∈ tags p, finishKey g = k) := by
  have hp {xs ys : List ℕ} {x y : ℕ} :
      (x,y) ∈ WangPatchCompiler.product xs ys ↔ x ∈ xs ∧ y ∈ ys := List.mem_product
  simp only [extraKeys, List.mem_append, List.mem_map, Prod.exists, hp, or_assoc,
    and_assoc, ← exists_and_left]

private theorem mem_longTags (p : Input) (h : Widths p) {g : ℕ} :
    g ∈ longTags p ↔ ∃ a : LongName (labels p), a.val.val = g := by
  rw [longTags, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hg, hl⟩
    let a : Fin p.2.length := ⟨g,hg⟩
    have ha : 2 ≤ weightAt p a.val := of_decide_eq_true hl
    exact ⟨⟨a, (weightAt_exact h a) ▸ ha⟩, rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.isLt, decide_eq_true ((weightAt_exact h a.val).symm ▸ a.property)⟩

theorem extraKeys_exact {p : Input} (h : Widths p) (k : Key) :
    k ∈ extraKeys p ↔ ∃ i : ExtraIndex (labels p), keyOf p i = k := by
  rw [extraKey_mem_cases]
  simp only [slots, tags, List.mem_range, mem_longTags p h]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,j,hj,rfl⟩ | ⟨g,⟨a,rfl⟩,rfl⟩ |
      ⟨g,⟨a,rfl⟩,i,hi,rfl⟩ | ⟨g,hg,rfl⟩)
    · exact ⟨.square ⟨i,hi⟩, rfl⟩
    · exact ⟨.commute ⟨i,hi⟩ ⟨j,hj⟩, rfl⟩
    · exact ⟨.anchor a, rfl⟩
    · exact ⟨.step a ⟨i,hi⟩, rfl⟩
    · exact ⟨.finish ⟨g,hg⟩, rfl⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | square i => exact Or.inl ⟨i.val, i.isLt, rfl⟩
    | commute i j => exact Or.inr (Or.inl ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩)
    | anchor g => exact Or.inr (Or.inr (Or.inl ⟨g.val.val, ⟨g,rfl⟩, rfl⟩))
    | step g i =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g.val.val, ⟨g,rfl⟩, i.val, i.isLt,rfl⟩)))
    | finish g => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g.val, g.isLt, rfl⟩)))

private theorem disjoint_kind {a b : List Key} {x y : ℕ} (hne : x ≠ y)
    (ha : ∀ k ∈ a, k.1 = x) (hb : ∀ k ∈ b, k.1 = y) : a.Disjoint b := by
  intro k hka hkb
  exact hne ((ha k hka).symm.trans (hb k hkb))

private theorem mapped_kind {A : Type} {xs : List A} {f : A → Key} {t : ℕ}
    (h : ∀ a, (f a).1 = t) : ∀ k ∈ xs.map f, k.1 = t := by
  rintro k hk
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hk
  exact h a

theorem extraKeys_nodup (p : Input) : (extraKeys p).Nodup := by
  have hs : (slots p).Nodup := List.nodup_range
  have ht : (tags p).Nodup := List.nodup_range
  have hl : (longTags p).Nodup := List.nodup_range.filter _
  have h₀ := hs.map (f := squareKey) (fun _ _ h => congrArg (fun k : Key => k.2.1) h)
  have hc : Function.Injective (fun z : ℕ × ℕ => commuteKey z.1 z.2) := by
    intro x y h
    exact congrArg (fun k : Key => k.2) h
  have h₁ := (hs.product hs).map hc
  have h₂ := hl.map (f := anchorKey) (fun _ _ h => congrArg (fun k : Key => k.2.1) h)
  have hp : Function.Injective (fun z : ℕ × ℕ => stepKey z.1 z.2) := by
    intro x y h
    exact congrArg (fun k : Key => k.2) h
  have h₃ := (hl.product hs).map hp
  have h₄ := ht.map (f := finishKey) (fun _ _ h => congrArg (fun k : Key => k.2.1) h)
  have k₀ : ∀ k ∈ (slots p).map squareKey, k.1 = 0 := mapped_kind (fun _ => rfl)
  have k₁ : ∀ k ∈ (WangPatchCompiler.product (slots p) (slots p)).map
      (fun z => commuteKey z.1 z.2), k.1 = 1 := mapped_kind (fun _ => rfl)
  have k₂ : ∀ k ∈ (longTags p).map anchorKey, k.1 = 2 := mapped_kind (fun _ => rfl)
  have k₃ : ∀ k ∈ (WangPatchCompiler.product (longTags p) (slots p)).map
      (fun z => stepKey z.1 z.2), k.1 = 3 := mapped_kind (fun _ => rfl)
  have k₄ : ∀ k ∈ (tags p).map finishKey, k.1 = 4 := mapped_kind (fun _ => rfl)
  unfold extraKeys
  rw [List.nodup_append', List.nodup_append', List.nodup_append', List.nodup_append']
  refine ⟨⟨⟨⟨h₀,h₁,disjoint_kind (by decide) k₀ k₁⟩,h₂,?_⟩,h₃,?_⟩,h₄,?_⟩
  · simp only [List.disjoint_append_left]
    exact ⟨disjoint_kind (by decide) k₀ k₂, disjoint_kind (by decide) k₁ k₂⟩
  · simp only [List.disjoint_append_left]
    exact ⟨⟨disjoint_kind (by decide) k₀ k₃, disjoint_kind (by decide) k₁ k₃⟩,
      disjoint_kind (by decide) k₂ k₃⟩
  · simp only [List.disjoint_append_left]
    exact ⟨⟨⟨disjoint_kind (by decide) k₀ k₄, disjoint_kind (by decide) k₁ k₄⟩,
      disjoint_kind (by decide) k₂ k₄⟩, disjoint_kind (by decide) k₃ k₄⟩

theorem keyWord_exact {p : Input} (hw : Widths p) (i : ExtraIndex (labels p)) :
    keyWord (p, keyOf p i) = encodedExtraWord p i := by
  cases i with
  | square i =>
      simp [keyWord, keyOf, squareKey, squareWord, encodedExtraWord,
        HaltingLCSCodeNamedPresentation.extraWord, genOf]
  | commute i j =>
      simp [keyWord, keyOf, commuteKey, commuteWord, encodedExtraWord,
        HaltingLCSCodeNamedPresentation.extraWord, genOf]
  | anchor g =>
      simp [keyWord, keyOf, anchorKey, anchorWord, encodedExtraWord,
        HaltingLCSCodeNamedPresentation.extraWord, genOf]
  | step g i =>
      have hb : labels p g.val i = bitValue ((rowAt p g.val.val).getD i.val false) := by
        rw [rowAt_get]
        rfl
      cases h : (rowAt p g.val.val)[i.val]?.getD false <;>
        simp [keyWord, keyOf, stepKey, stepWord, encodedExtraWord,
          HaltingLCSCodeNamedPresentation.extraWord, HaltingLCSCodeNamedPresentation.stepLetter,
          genOf, hb, h, bitValue, List.getD_eq_getElem?_getD]
  | finish g =>
      have hzero : labels p g = 0 ↔ weightAt p g.val = 0 := by
        rw [weightAt_exact hw g]
        exact ⟨fun h => by simp [h, CVYBase.weight, CVYBase.support], fun h => by
          by_contra hn
          have hp := CVYBase.weight_pos_iff.mpr hn
          omega⟩
      simp only [keyWord, keyOf, finishKey, encodedExtraWord,
        HaltingLCSCodeNamedPresentation.extraWord, HaltingLCSCodeNamedPresentation.finishWord,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, Prod.fst, Prod.snd, ite_false, ite_eq_left rfl,
        finishWord, rowAt_get]
      by_cases hz : labels p g = 0
      · simp [hz, hzero.mp hz, genOf]
      · have hz' : weightAt p g.val ≠ 0 := fun h => hz (hzero.mpr h)
        by_cases h1 : CVYBase.weight (labels p g) = 1
        · have h1' : weightAt p g.val = 1 := (weightAt_exact hw g).trans h1
          have hi :
              (HaltingLCSCodeNamedPresentation.singleIndex (labels p g) h1).val =
                (p.2.get g).idxOf true := singleIndex_val (hw _ (List.get_mem _ _)) h1
          simp [hz,hz',h1,h1',genOf,hi]
        · have h1' : weightAt p g.val ≠ 1 := fun h => h1 ((weightAt_exact hw g).symm.trans h)
          simp [hz,hz',h1,h1',genOf, Fin.val_last]

/-- The exact bijection of native occurrence keys with the original typed
index. In particular, equality of emitted words does not remove occurrences. -/
noncomputable def extraEquiv (p : Input) (hw : Widths p) :
    ExtraIndex (labels p) ≃ {k : Key // k ∈ extraKeys p} :=
  Equiv.ofBijective (fun i => ⟨keyOf p i, (extraKeys_exact hw _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => keyOf_injective p (congrArg Subtype.val h), by
      rintro ⟨k,hk⟩
      obtain ⟨i,hi⟩ := (extraKeys_exact hw _).mp hk
      exact ⟨i, Subtype.ext hi⟩⟩

theorem extraKey_ofFn (p : Input) (hw : Widths p) :
    ∃ e : Fin (extraKeys p).length ≃ ExtraIndex (labels p),
      ∀ i, (extraKeys p).get i = keyOf p (e i) := by
  let read : Fin (extraKeys p).length → {k : Key // k ∈ extraKeys p} :=
    fun i => ⟨(extraKeys p).get i,List.get_mem _ _⟩
  have hread : Function.Bijective read := by
    constructor
    · intro i j h
      exact (extraKeys_nodup p).injective_get (congrArg Subtype.val h)
    · rintro ⟨k,hk⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hk
      exact ⟨i,Subtype.ext hi⟩
  let e := (Equiv.ofBijective read hread).trans (extraEquiv p hw).symm
  refine ⟨e, fun i => ?_⟩
  have h := (extraEquiv p hw).apply_symm_apply (read i)
  exact (congrArg Subtype.val h).symm

theorem extraKey_card (p : Input) (hw : Widths p) :
    (extraKeys p).length = Fintype.card (ExtraIndex (labels p)) := by
  obtain ⟨e,_⟩ := extraKey_ofFn p hw
  simpa using Fintype.card_congr e

/-- Uniform completion weights use the typed ticket cardinality, with one
list position for every typed ticket regardless of duplicate spelled words. -/
theorem uniform_exact (p : Input) (hw : Widths p) :
    ∃ e : Fin (extraKeys p).length ≃ ExtraIndex (labels p),
      uniform p = List.ofFn (fun i =>
        (encodedExtraWord p (e i), 1, Fintype.card (ExtraIndex (labels p)))) := by
  obtain ⟨e,he⟩ := extraKey_ofFn p hw
  refine ⟨e,?_⟩
  apply List.ext_getElem (by simp [uniform_length])
  intro i hi hr
  have hk : i < (extraKeys p).length := by simpa only [uniform_length] using hi
  simp only [uniform, extraWords, List.getElem_map, List.getElem_ofFn]
  change (keyWord (p,(extraKeys p).get ⟨i,hk⟩), 1, (extraKeys p).length) =
    (encodedExtraWord p (e ⟨i,hk⟩), 1, Fintype.card (ExtraIndex (labels p)))
  apply Prod.ext
  · change keyWord (p,(extraKeys p).get ⟨i,hk⟩) = encodedExtraWord p (e ⟨i,hk⟩)
    rw [he, keyWord_exact hw]
  · exact congrArg (fun n : ℕ => ((1 : ℕ),n)) (extraKey_card p hw)

end HaltingLCS.NativeCodeExtras

#print axioms HaltingLCS.NativeCodeExtras.extraKeys_exact
#print axioms HaltingLCS.NativeCodeExtras.extraKeys_nodup
#print axioms HaltingLCS.NativeCodeExtras.keyWord_exact
#print axioms HaltingLCS.NativeCodeExtras.uniform_exact
