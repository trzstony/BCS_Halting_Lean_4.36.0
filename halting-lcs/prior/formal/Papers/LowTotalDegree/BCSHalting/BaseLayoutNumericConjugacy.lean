module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! Numeric access to the actual conjugacy words, including every
variable-length intermediate position in the original relator. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericConjugacy

open Primrec Encodable BaseLayoutNumericCodes
open HaltingLinearCompiler BaseSlofstraCompiler

abbrev Table := List (ℕ × List ℕ)
abbrev Context := Table × ℕ
abbrev Triple := ℕ × ℕ × ℕ

def wordAt (L : Table) (k : ℕ) : List ℕ := (L.lookup k).getD []

theorem wordAt_rec : Primrec₂ wordAt :=
  option_getD.comp (listLookup.comp snd fst) (const [])

def mid (k b n i : ℕ) : ℕ :=
  if i = 0 ∨ i = n then tag 4 b else tag 6 (Nat.pair k (Nat.pair b i))

theorem mid_rec {A : Type} [Primcodable A] {k b n i : A → ℕ}
    (hk : Primrec k) (hb : Primrec b) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => mid (k a) (b a) (n a) (i a) :=
  Primrec.ite ((Primrec.eq.comp hi (const 0)).or (Primrec.eq.comp hi hn))
    ((tag_rec 4).comp hb)
    ((tag_rec 6).comp (Primrec₂.natPair.comp hk (Primrec₂.natPair.comp hb hi)))

def letterConj (_ : Context) (i : ℕ) : Triple :=
  (tag 3 0, tag 0 i, tag 1 i)

def generatorConj (_ : Context) (q : ℕ) : Triple :=
  let (i, b) := q.unpair
  if b = 1 then (tag 4 1, tag 0 i, tag 5 i)
  else (tag 4 0, tag 5 i, tag 2 (Nat.pair i i))

def positionConj (a : Context) (q : ℕ) : Triple :=
  let (k, m) := q.unpair
  let (b, i) := m.unpair
  let w := wordAt a.1 k
  (tag 0 (w.getD i 0), mid k b w.length (i + 1), mid k b w.length i)

def markerConj (a : Context) (_ : ℕ) : Triple :=
  (tag 7 0, tag 0 a.2, (right^[8]) 0)

def conjugacyCode : Context → ℕ → Triple :=
  branch letterConj (branch generatorConj (branch positionConj markerConj))

private theorem letterConj_rec : Primrec₂ letterConj :=
  (const _).pair (((tag_rec 0).comp snd).pair ((tag_rec 1).comp snd))

private theorem generatorConj_rec : Primrec₂ generatorConj := by
  have hi : Primrec fun z : Context × ℕ => z.2.unpair.1 := fst.comp (unpair.comp snd)
  have hb : Primrec fun z : Context × ℕ => z.2.unpair.2 := snd.comp (unpair.comp snd)
  exact Primrec.ite (Primrec.eq.comp hb (const 1))
    ((const _).pair (((tag_rec 0).comp hi).pair ((tag_rec 5).comp hi)))
    ((const _).pair (((tag_rec 5).comp hi).pair ((tag_rec 2).comp (Primrec₂.natPair.comp hi hi))))

private theorem positionConj_rec : Primrec₂ positionConj := by
  let X := Context × ℕ
  have hk : Primrec fun z : X => z.2.unpair.1 := fst.comp (unpair.comp snd)
  have hm : Primrec fun z : X => z.2.unpair.2.unpair := unpair.comp (snd.comp (unpair.comp snd))
  have hb := fst.comp hm
  have hi := snd.comp hm
  have hw := wordAt_rec.comp (fst.comp fst) hk
  have hn := list_length.comp hw
  exact ((tag_rec 0).comp ((list_getD 0).comp hw hi)).pair
    ((mid_rec hk hb hn (nat_add.comp hi (const 1))).pair (mid_rec hk hb hn hi))

private theorem markerConj_rec : Primrec₂ markerConj :=
  (const _).pair (((tag_rec 0).comp (snd.comp fst)).pair (const _))

theorem conjugacyCode_rec : Primrec₂ conjugacyCode :=
  branch_rec _ _ letterConj_rec
    (branch_rec _ _ generatorConj_rec (branch_rec _ _ positionConj_rec markerConj_rec))

variable {I K : Type} [Encodable I] [Encodable K] (r : K → List I)

def encodeConj (z : Conjugacy (Var I K r)) : Triple :=
  (encode z.conjugator, encode z.source, encode z.target)

theorem mid_exact (k : K) (b : Bool) (i : Fin ((r k).length + 1)) :
    mid (encode k) (encode b) (r k).length i = encode (midVar r k b i) := by
  by_cases h : i.val = 0 ∨ i.val = (r k).length
  · simp only [mid, midVar, ite_eq_left h, d_code]
  · simp only [mid, midVar, ite_eq_right h, mid_code]

theorem conjugacyCode_exact (T : Table) (j : I)
    (hT : ∀ k, wordAt T (encode k) = (r k).map encode) (q : ConjIdx r) :
    conjugacyCode (T, encode j) (encode q) = encodeConj r (conjugacy r j q) := by
  rcases q with i | ⟨i, b⟩ | ⟨k, b, i⟩ | ⟨⟩
  · change conjugacyCode (T, encode j) (left (encode i)) = _
    simp only [conjugacyCode, branch_left, letterConj]
    rfl
  · change conjugacyCode (T, encode j) (right (left (Nat.pair (encode i) (encode b)))) = _
    simp only [conjugacyCode, branch_right, branch_left, generatorConj, Nat.unpair_pair]
    cases b <;> rfl
  · have hg : ((r k).map encode).getD (i : ℕ) 0 = encode ((r k).get i) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      rfl
    simp only [conjugacyCode, encode_inr, encode_inl]
    change branch letterConj (branch generatorConj (branch positionConj markerConj)) _
      (right (right (left (Nat.pair (encode k) (Nat.pair (encode b) i))))) = _
    simp only [branch_left, branch_right, positionConj, Nat.unpair_pair, hT, List.length_map, hg,
      conjugacy, encodeConj, x_code]
    rw [← mid_exact r k b i.succ, ← mid_exact r k b i.castSucc]
    rfl
  · change conjugacyCode (T, encode j) (right (right (right _))) = _
    simp only [conjugacyCode, branch_right, markerConj]
    rfl

end Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericConjugacy
