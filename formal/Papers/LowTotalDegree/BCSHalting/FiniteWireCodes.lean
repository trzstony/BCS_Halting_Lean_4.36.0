module

public import Papers.LowTotalDegree.BCSHalting.BaseCodeRecognition
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability

/-! Exact wire-code enumeration over sums, products, dependent pairs, and
finite tuples. Order and deduplication match Encodable.sortedUniv. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteWireCodes

open Primrec Encodable BaseLayoutNumericCodes BaseCodeRecognition

def Covers (L : List ℕ) (A : Type) [Encodable A] : Prop :=
  ∀ z, z ∈ L ↔ ∃ a : A, z = encode a

theorem covers_finiteCodes (A : Type) [Fintype A] [Encodable A] :
    Covers (finiteCodes (A := A)) A := by
  intro z
  simpa only [List.contains_iff_mem] using finiteCodes_spec A z

def taggedCodes (L R : List ℕ) : List ℕ := L.map left ++ R.map right

def pairWith (x : ℕ) (L : List ℕ) : List ℕ := L.map (Nat.pair x)

def depCodes (L : List ℕ) (F : ℕ → List ℕ) : List ℕ :=
  L.flatMap (fun i => pairWith i (F i))

def pairCodes (L R : List ℕ) : List ℕ := depCodes L (fun _ => R)

theorem taggedCodes_rec : Primrec₂ taggedCodes :=
  list_append.comp (list_map fst (left_rec.comp snd).to₂)
    (list_map snd (right_rec.comp snd).to₂)

theorem pairWith_rec : Primrec₂ pairWith :=
  list_map snd (Primrec₂.natPair.comp (fst.comp fst) snd).to₂

theorem depCodes_rec {E : Type} [Primcodable E] {L : E → List ℕ} {F : E → ℕ → List ℕ}
    (hL : Primrec L) (hF : Primrec₂ F) : Primrec fun e => depCodes (L e) (F e) :=
  list_flatMap hL ((pairWith_rec.comp snd hF).to₂)

theorem pairCodes_rec : Primrec₂ pairCodes :=
  depCodes_rec fst (snd.comp fst)

theorem taggedCodes_cover {A B : Type} [Encodable A] [Encodable B] {L R : List ℕ}
    (hL : Covers L A) (hR : Covers R B) : Covers (taggedCodes L R) (A ⊕ B) := by
  intro z
  simp only [taggedCodes, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨a, rfl⟩ := (hL _).1 hx
      exact ⟨.inl a, rfl⟩
    · obtain ⟨b, rfl⟩ := (hR _).1 hy
      exact ⟨.inr b, rfl⟩
  · rintro ⟨a | b, rfl⟩
    · exact .inl ⟨_, (hL _).2 ⟨a, rfl⟩, rfl⟩
    · exact .inr ⟨_, (hR _).2 ⟨b, rfl⟩, rfl⟩

theorem depCodes_cover {A : Type} [Encodable A] {B : A → Type} [∀ a, Encodable (B a)]
    {L : List ℕ} {F : ℕ → List ℕ} (hL : Covers L A) (hF : ∀ a, Covers (F (encode a)) (B a)) :
    Covers (depCodes L F) (Sigma B) := by
  intro z
  simp only [depCodes, pairWith, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    obtain ⟨a, rfl⟩ := (hL _).1 hi
    obtain ⟨b, rfl⟩ := (hF a _).1 hj
    exact ⟨⟨a, b⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, (hL _).2 ⟨a, rfl⟩, _, (hF a _).2 ⟨b, rfl⟩, rfl⟩

theorem pairCodes_cover {A B : Type} [Encodable A] [Encodable B] {L R : List ℕ}
    (hL : Covers L A) (hR : Covers R B) : Covers (pairCodes L R) (A × B) := by
  intro z
  simp only [pairCodes, depCodes, pairWith, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    obtain ⟨a, rfl⟩ := (hL _).1 hi
    obtain ⟨b, rfl⟩ := (hR _).1 hj
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, (hL _).2 ⟨a, rfl⟩, _, (hR _).2 ⟨b, rfl⟩, rfl⟩

theorem covers_equiv {A B : Type} [Encodable A] [Encodable B] {L : List ℕ}
    (e : A ≃ B) (he : ∀ a, encode a = encode (e a)) (h : Covers L B) : Covers L A := by
  intro z
  rw [h z]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e a, he a⟩

private theorem orderedInsert_rec :
    Primrec₂ (List.orderedInsert ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  let Z := (ℕ × List ℕ) × (ℕ × List ℕ × List ℕ)
  have ha : Primrec fun z : Z => z.1.1 := fst.comp fst
  have hb : Primrec fun z : Z => z.2.1 := fst.comp snd
  have ht : Primrec fun z : Z => z.2.2.1 := fst.comp (snd.comp snd)
  have ht' : Primrec fun z : Z => z.2.2.2 := snd.comp (snd.comp snd)
  apply (list_rec snd (list_cons.comp fst (const [])) <| to₂ <|
    Primrec.ite (nat_le.comp ha hb) (list_cons.comp ha (list_cons.comp hb ht))
      (list_cons.comp hb ht')).of_eq
  rintro ⟨a, l⟩
  induction l with
  | nil => rw [List.orderedInsert_nil]
  | cons b l ih => simp [List.orderedInsert_cons, ih]

private theorem sort_rec : Primrec (List.insertionSort ((· ≤ ·) : ℕ → ℕ → Prop)) := by
  have h : Primrec fun l : List ℕ => l.foldr (List.orderedInsert (· ≤ ·)) [] :=
    list_foldr .id (const []) ((orderedInsert_rec.comp (fst.comp snd) (snd.comp snd)).to₂)
  refine h.of_eq fun l => ?_
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, List.insertionSort_cons, ih]

def canonicalCodes (L : List ℕ) : List ℕ := L.dedup.insertionSort (· ≤ ·)

theorem canonicalCodes_rec : Primrec canonicalCodes :=
  sort_rec.comp PrecisionGateComputability.dedup_rec

theorem canonicalCodes_exact {A : Type} [Encodable A] [Fintype A] {L : List ℕ}
    (h : Covers L A) : canonicalCodes L = finiteCodes (A := A) := by
  have hn₁ : (canonicalCodes L).Nodup :=
    (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)
  have hn₂ : (finiteCodes (A := A)).Nodup := (sortedUniv_nodup A).map encode_injective
  have hp : List.Perm (canonicalCodes L) (finiteCodes (A := A)) := by
    apply (List.perm_ext_iff_of_nodup hn₁ hn₂).2
    intro a
    rw [canonicalCodes, List.mem_insertionSort, List.mem_dedup, h a, covers_finiteCodes A a]
  have hs₁ : (canonicalCodes L).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
  have hs₂ : (finiteCodes (A := A)).Pairwise (· ≤ ·) := by
    have : Std.Antisymm (fun a b : A => encode a ≤ encode b) :=
      ⟨fun _ _ hab hba => encode_injective (le_antisymm hab hba)⟩
    unfold finiteCodes sortedUniv
    exact List.Pairwise.map _ (fun _ _ hab => hab) (Finset.pairwise_sort _ _)
  exact hp.eq_of_pairwise' hs₁ hs₂

end Papers.LowTotalDegree.BCSHalting.FiniteWireCodes
