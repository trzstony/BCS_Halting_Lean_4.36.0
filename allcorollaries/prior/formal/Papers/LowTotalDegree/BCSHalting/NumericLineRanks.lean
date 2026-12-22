module

public import Papers.LowTotalDegree.BCSHalting.FiniteWireSets
public import Papers.LowTotalDegree.BCSHalting.NumericFieldLabels
public import Papers.LowTotalDegree.BCSHalting.CanonicalVerifierLines
public import Mathlib.Data.List.MinMax
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability

/-! Canonical line anchors, ordered by the original q-adic point ranking
rather than by the unrelated tuple wire code. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.NumericLineRanks

open Primrec Encodable FiniteWireSets FiniteWireCodes
open NumericFieldLabels NumericRepeatedLayout
open scoped BigOperators

def setEntries (n : ℕ) : List ℕ := (decode (α := List ℕ) n).getD []

theorem setEntries_rec : Primrec setEntries :=
  option_getD.comp Primrec.decode (const [])

theorem setEntries_spec {A : Type} [Encodable A] (s : Finset A) (z : ℕ) :
    z ∈ setEntries (encode s) ↔ ∃ a ∈ s, z = encode a := by
  let r : A → A → Prop := fun a b => encode a ≤ encode b
  have : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => encode_injective (le_antisymm h₁ h₂)⟩
  let L := (s.sort r).map encode
  have h (z : ℕ) : z ∈ L ↔ ∃ a ∈ s, z = encode a := by
    simp only [L, List.mem_map, Finset.mem_sort, eq_comm]
  rw [← setCode_exact h]
  simpa only [setEntries, setCode, encodek, Option.getD_some, canonicalCodes,
    List.mem_insertionSort, List.mem_dedup] using h z

def rankDigits (q : ℕ) (l : List ℕ) : ℕ := l.foldr (fun d a => d + q * a) 0

theorem rankDigits_rec (q : ℕ) : Primrec (rankDigits q) :=
  list_foldr .id (const 0) ((nat_add.comp fst (nat_mul.comp (const q) snd)).comp snd).to₂

theorem rankDigits_ofFn (q : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    rankDigits q (List.ofFn f) = ∑ i, f i * q ^ i.val := by
  induction n with
  | zero => simp [rankDigits]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change f 0 + q * rankDigits q (List.ofFn (fun i : Fin n => f i.succ)) = _
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

def pointRank (q z : ℕ) : ℕ := rankDigits q (tupleEntries z)

theorem pointRank_rec (q : ℕ) : Primrec (pointRank q) :=
  (rankDigits_rec q).comp tupleEntries_rec

variable {F : Type} [Field F] {q : ℕ}

omit [Field F] in
theorem pointRank_exact (e : F ≃ Fin q) {n : ℕ} (p : Fin n → F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    pointRank q (encode p) = (CanonicalVerifierLines.pointLabel e p).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold pointRank
  rw [entries_exact e, rankDigits_ofFn]
  rfl

def rankList (q z : ℕ) : List ℕ := (setEntries z).map (pointRank q)

theorem rankList_rec (q : ℕ) : Primrec (rankList q) :=
  list_map setEntries_rec ((pointRank_rec q).comp snd).to₂

def foldMinimum (cap : ℕ) (L : List ℕ) : ℕ := L.foldr min cap

theorem foldMinimum_rec : Primrec₂ foldMinimum :=
  (list_foldr snd fst ((nat_min.comp fst snd).comp snd).to₂).to₂

private theorem foldMinimum_eq {cap m : ℕ} {L : List ℕ} (hc : m ≤ cap)
    (hm : m ∈ L) (hB : ∀ z ∈ L, m ≤ z) : foldMinimum cap L = m := by
  apply le_antisymm
  · exact List.min_le_of_le' cap hm le_rfl
  · clear hm
    unfold foldMinimum
    induction L with
    | nil => exact hc
    | cons d L ih =>
      exact le_min (hB d (by simp)) (ih (fun z hz => hB z (by simp [hz])))

def rankFirst (q n z : ℕ) : ℕ := foldMinimum (q ^ n) (rankList q z)

def rankSecond (q n z : ℕ) : ℕ :=
  foldMinimum (q ^ n) ((rankList q z).filter (· != rankFirst q n z))

private theorem pow_rec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem rankFirst_rec (q : ℕ) : Primrec₂ (rankFirst q) :=
  (foldMinimum_rec.comp (pow_rec.comp (const q) fst) ((rankList_rec q).comp snd)).to₂

theorem rankSecond_rec (q : ℕ) : Primrec₂ (rankSecond q) := by
  have h : Primrec (fun p : ℕ × ℕ => ((rankList q) p.2).filter (· != rankFirst q p.1 p.2)) :=
    PrecisionGateComputability.filter_rec _ _ ((rankList_rec q).comp snd)
      ((Primrec.not.comp (Primrec.beq.comp snd ((rankFirst_rec q).comp (fst.comp fst)
        (snd.comp fst)))).to₂)
  exact (foldMinimum_rec.comp (pow_rec.comp (const q) fst) h).to₂

variable [Fintype F] [DecidableEq F]

theorem rankList_exact (e : F ≃ Fin q) {n : ℕ} (l : LocalVerifierSampler.Line F n) (z : ℕ) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    z ∈ rankList q (encode l.val) ↔ ∃ a ∈ CanonicalVerifierLines.labeledLine e l, z = a.val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  unfold rankList
  simp only [List.mem_map, setEntries_spec]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨CanonicalVerifierLines.pointLabel e a, Finset.mem_map_equiv.mpr (by simpa only
      [Equiv.symm_apply_apply] using ha), pointRank_exact e a⟩
  · rintro ⟨a, ha, rfl⟩
    let p := (CanonicalVerifierLines.pointLabel e).symm a
    have hp : p ∈ l.val := Finset.mem_map_equiv.mp ha
    exact ⟨encode p, ⟨p, hp, rfl⟩, by rw [pointRank_exact e p]; simp [p]⟩

theorem rankFirst_exact (e : F ≃ Fin q) {n : ℕ} (l : LocalVerifierSampler.Line F n) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    rankFirst q n (encode l.val) = (CanonicalVerifierLines.first e l).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  apply foldMinimum_eq (CanonicalVerifierLines.first e l).isLt.le
  · exact (rankList_exact e l _).mpr ⟨_, CanonicalVerifierLines.first_mem e l, rfl⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := (rankList_exact e l _).mp hz
    exact Finset.min'_le _ _ ha

theorem rankSecond_exact (e : F ≃ Fin q) {n : ℕ} (l : LocalVerifierSampler.Line F n) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    rankSecond q n (encode l.val) = (CanonicalVerifierLines.second e l).val := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  have hm (z : ℕ) :
      z ∈ (rankList q (encode l.val)).filter (· != rankFirst q n (encode l.val)) ↔
        ∃ a ∈ (CanonicalVerifierLines.labeledLine e l).erase (CanonicalVerifierLines.first
          e l), z = a.val := by
    simp only [List.mem_filter, rankList_exact e l, rankFirst_exact e l, bne_iff_ne,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨a, ⟨fun q => hn (congrArg Fin.val q), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hn, ha⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun q => hn (Fin.ext q)⟩
  apply foldMinimum_eq (CanonicalVerifierLines.second e l).isLt.le
  · exact (hm _).mpr ⟨_, CanonicalVerifierLines.second_mem_erase e l, rfl⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := (hm _).mp hz
    exact Finset.min'_le _ _ ha


def digit (q a i : ℕ) : ℕ := a / q ^ i % q

theorem digit_rec (q : ℕ) : Primrec₂ (digit q) :=
  (nat_mod.comp (nat_div.comp fst (pow_rec.comp (const q) snd)) (const q)).to₂

omit [Field F] [Fintype F] [DecidableEq F] in
theorem digit_exact (e : F ≃ Fin q) {n : ℕ} (a : Fin (q ^ n)) (i : Fin n) :
    digit q a.val i.val = (e ((CanonicalVerifierLines.pointLabel e).symm a i)).val := by
  simp [digit, CanonicalVerifierLines.pointLabel, finFunctionFinEquiv]

def alongDigits (e : F ≃ Fin q) (n a b z : ℕ) : List ℕ :=
  (List.range n).map (fun i => labelOp e (· + ·) (digit q a i)
    (labelOp e (· * ·) z (labelOp e (· - ·) (digit q b i) (digit q a i))))

omit [Fintype F] [DecidableEq F] in
theorem alongDigits_rec (e : F ≃ Fin q) :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => alongDigits e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let A := ℕ × ℕ × ℕ × ℕ
  let B := A × ℕ
  have hA : Primrec (fun p : B => digit q p.1.2.1 p.2) :=
    (digit_rec q).comp (fst.comp (snd.comp fst)) snd
  have hB : Primrec (fun p : B => digit q p.1.2.2.1 p.2) :=
    (digit_rec q).comp (fst.comp (snd.comp (snd.comp fst))) snd
  have hz : Primrec (fun p : B => p.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  have hSub := (labelOp_rec e (· - ·)).comp hB hA
  have hMul := (labelOp_rec e (· * ·)).comp hz hSub
  have hAdd := (labelOp_rec e (· + ·)).comp hA hMul
  exact list_map (list_range.comp fst) hAdd.to₂

omit [Fintype F] [DecidableEq F] in
theorem alongDigits_exact (e : F ≃ Fin q) {n : ℕ} (a b : Fin (q ^ n)) (z : F) :
    alongDigits e n a.val b.val (e z).val =
      List.ofFn (fun i => (e ((CanonicalVerifierLines.pointLabel e).symm a i +
        z * ((CanonicalVerifierLines.pointLabel e).symm b i -
          (CanonicalVerifierLines.pointLabel e).symm a i))).val) := by
  apply List.ext_getElem
  · simp [alongDigits]
  · intro i hi₁ hi₂
    have hi : i < n := by simpa using hi₂
    simp only [alongDigits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [digit_exact e a ⟨i, hi⟩, digit_exact e b ⟨i, hi⟩]
    simp only [labelOp_exact]

theorem canonicalPointDigits_exact (e : F ≃ Fin q) {n : ℕ} (l : LocalVerifierSampler.Line F n)
    (z : F) :
    letI : Encodable F := Encodable.ofEquiv (Fin q) e
    alongDigits e n (rankFirst q n (encode l.val)) (rankSecond q n (encode l.val)) (e z).val =
      List.ofFn (fun i => (e (CanonicalVerifierLines.point e l z i)).val) := by
  let : Encodable F := Encodable.ofEquiv (Fin q) e
  rw [rankFirst_exact e l, rankSecond_exact e l, alongDigits_exact]
  rfl

end Papers.LowTotalDegree.BCSHalting.NumericLineRanks
