module

public import Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericConjugacy
public import Papers.LowTotalDegree.BCSHalting.BaseRowOrder
import Mathlib.Tactic

/-! The numerical base-row program matches the original Slofstra compiler,
including the ordered incidence lists, parity, and all six extra rows per
conjugacy. No row is regenerated with a different variable numbering. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericRows

open Primrec Encodable HaltingLinearCompiler BaseSlofstraCompiler BaseRowOrder
open BaseLayoutNumericCodes BaseLayoutNumericConjugacy

def pairRow (_ : Context) (q : ℕ) : List ℕ :=
  [tag 0 q.unpair.1, tag 1 q.unpair.2, tag 2 q]

def markedRow (T : Context) (_ : ℕ) : List ℕ :=
  [tag 0 T.2, (right^[8]) 0]

def initialRow : Context → ℕ → List ℕ := branch pairRow markedRow

def niceExtra₀ (_ : Context) (v : ℕ) : List ℕ :=
  [tag 0 v, tag 1 v, tag 2 v]

def niceExtra₁ (_ : Context) (v : ℕ) : List ℕ :=
  [tag 0 v, tag 4 0, tag 3 v]

def niceExtra₂ (T : Context) (k : ℕ) : List ℕ :=
  let c := conjugacyCode T k
  [tag 1 c.2.1, tag 2 c.2.2, (right^[5]) k]

def niceSynth : Context → ℕ → List ℕ := branch niceExtra₀ (branch niceExtra₁ niceExtra₂)

def niceRow : Context → ℕ → List ℕ :=
  branch (fun T i => (initialRow T i).map left) niceSynth

def niceConj₀ (_ : Context) (v : ℕ) : BaseLayoutNumericConjugacy.Triple :=
  (tag 4 0, tag 1 v, tag 2 v)

def niceConj₁ (T : Context) (k : ℕ) : BaseLayoutNumericConjugacy.Triple :=
  let c := conjugacyCode T k
  (tag 3 c.1, tag 1 c.2.1, tag 2 c.2.2)

def niceConj : Context → ℕ → BaseLayoutNumericConjugacy.Triple := branch niceConj₀ niceConj₁

def auxiliary (k i : ℕ) : ℕ := right (Nat.pair k i)

def sixRows (c : BaseLayoutNumericConjugacy.Triple) (k : ℕ) : List (List ℕ) :=
  let u := auxiliary k
  [[left c.1, u 0, u 1], [left c.2.1, u 1, u 2], [u 2, u 3, u 4],
    [left c.1, u 4, u 5], [left c.2.2, u 5, u 6], [u 0, u 3, u 6]]

def extraRows (T : Context) (q : ℕ) : List ℕ :=
  let (k, i) := q.unpair
  (sixRows (niceConj T k) k).getD i []

def rowWords : Context → ℕ → List ℕ :=
  branch (fun T i => (niceRow T i).map left) extraRows

def rowRhs (i : ℕ) : Bool := !i.bodd && !i.div2.bodd && i.div2.div2.bodd

def row (T : Context) (i : ℕ) : List ℕ × Bool := (rowWords T i, rowRhs i)

section Recursion

private theorem three_rec {A : Type} [Primcodable A] {a b c : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) : Primrec fun x => [a x, b x, c x] :=
  list_cons.comp ha (list_cons.comp hb (list_cons.comp hc (const [])))

private theorem pairRow_rec : Primrec₂ pairRow :=
  three_rec ((tag_rec 0).comp (fst.comp (unpair.comp snd)))
    ((tag_rec 1).comp (snd.comp (unpair.comp snd))) ((tag_rec 2).comp snd)

private theorem markedRow_rec : Primrec₂ markedRow :=
  list_cons.comp ((tag_rec 0).comp (snd.comp fst)) (const _)

private theorem initialRow_rec : Primrec₂ initialRow :=
  branch_rec _ _ pairRow_rec markedRow_rec

private theorem mapLeft_rec : Primrec (List.map left) := list_map .id (left_rec.comp snd).to₂

private theorem niceExtra₀_rec : Primrec₂ niceExtra₀ :=
  three_rec ((tag_rec 0).comp snd) ((tag_rec 1).comp snd) ((tag_rec 2).comp snd)

private theorem niceExtra₁_rec : Primrec₂ niceExtra₁ :=
  three_rec ((tag_rec 0).comp snd) (const _) ((tag_rec 3).comp snd)

private theorem niceExtra₂_rec : Primrec₂ niceExtra₂ := by
  have hd (k : ℕ) : Primrec ((right^[k]) : ℕ → ℕ) := by
    induction k with
    | zero => exact .id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact right_rec.comp ih
  exact three_rec ((tag_rec 1).comp (fst.comp (snd.comp conjugacyCode_rec)))
    ((tag_rec 2).comp (snd.comp (snd.comp conjugacyCode_rec))) ((hd 5).comp snd)

private theorem niceRow_rec : Primrec₂ niceRow :=
  branch_rec _ _ (mapLeft_rec.comp initialRow_rec)
    (branch_rec _ _ niceExtra₀_rec (branch_rec _ _ niceExtra₁_rec niceExtra₂_rec))

private theorem niceConj_rec : Primrec₂ niceConj :=
  branch_rec _ _ ((const _).pair (((tag_rec 1).comp snd).pair ((tag_rec 2).comp snd)))
    (((tag_rec 3).comp (fst.comp conjugacyCode_rec)).pair
      (((tag_rec 1).comp (fst.comp (snd.comp conjugacyCode_rec))).pair
        ((tag_rec 2).comp (snd.comp (snd.comp conjugacyCode_rec)))))

private theorem sixRows_rec : Primrec₂ sixRows := by
  have h (j : ℕ) : Primrec fun x : BaseLayoutNumericConjugacy.Triple × ℕ => auxiliary x.2 j :=
    right_rec.comp (Primrec₂.natPair.comp snd (const j))
  exact list_cons.comp (three_rec (left_rec.comp (fst.comp fst)) (h 0) (h 1)) <|
    list_cons.comp (three_rec (left_rec.comp (fst.comp (snd.comp fst))) (h 1) (h 2)) <|
    list_cons.comp (three_rec (h 2) (h 3) (h 4)) <|
    list_cons.comp (three_rec (left_rec.comp (fst.comp fst)) (h 4) (h 5)) <|
    list_cons.comp (three_rec (left_rec.comp (snd.comp (snd.comp fst))) (h 5) (h 6)) <|
    list_cons.comp (three_rec (h 0) (h 3) (h 6)) (const [])

private theorem extraRows_rec : Primrec₂ extraRows := by
  have hk : Primrec fun x : Context × ℕ => x.2.unpair.1 := fst.comp (unpair.comp snd)
  exact (list_getD []).comp (sixRows_rec.comp (niceConj_rec.comp fst hk) hk)
    (snd.comp (unpair.comp snd))

theorem rowWords_rec : Primrec₂ rowWords :=
  branch_rec _ _ (mapLeft_rec.comp niceRow_rec) extraRows_rec

theorem rowRhs_rec : Primrec rowRhs :=
  Primrec.and.comp (Primrec.and.comp (Primrec.not.comp nat_bodd)
    (Primrec.not.comp (nat_bodd.comp nat_div2))) (nat_bodd.comp (nat_div2.comp nat_div2))

theorem row_rec : Primrec₂ row :=
  Primrec.pair rowWords_rec (rowRhs_rec.comp snd)

end Recursion

section Exact

variable {I K : Type} [DecidableEq I] [DecidableEq K] [Encodable I] [Encodable K] (r : K → List I)
variable (T : Table) (j : I)

abbrev IC := ConjIdx r
abbrev IV := Var I K r
abbrev CV := FinalVar (IV r) (IC r)
abbrev RX := FinalRow (HaltingLinearCompiler.Row I) (IV r) (IC r)

theorem initialRow_exact (q : HaltingLinearCompiler.Row I) :
    initialRow (T, encode j) (encode q) = ((linearOrder r j).letters q).map encode := by
  rcases q with ⟨i, l⟩ | ⟨⟩
  · change initialRow (T, encode j) (left (Nat.pair (encode i) (encode l))) = _
    simp only [initialRow, branch_left, pairRow, Nat.unpair_pair]
    rfl
  · change initialRow (T, encode j) (right 0) = _
    simp only [initialRow, branch_right, markedRow]
    rfl

omit [DecidableEq I] [DecidableEq K] in
theorem niceSynth_exact (hT : ∀ k, wordAt T (encode k) = (r k).map encode)
    (q : NiceExtra (IV r) (IC r)) :
    niceSynth (T, encode j) (encode q) =
      let w := niceExtra (conjugacy r j) q
      [encode w.a, encode w.b, encode w.c] := by
  rcases q with v | v | c
  · change niceSynth (T, encode j) (left (encode v)) = _
    simp only [niceSynth, branch_left, niceExtra₀]
    rfl
  · change niceSynth (T, encode j) (right (left (encode v))) = _
    simp only [niceSynth, branch_right, branch_left, niceExtra₁]
    rfl
  · change niceSynth (T, encode j) (right (right (encode c))) = _
    simp only [niceSynth, branch_right, niceExtra₂, conjugacyCode_exact r T j hT c]
    rfl

def niceCodeTriple (z : Conjugacy (NiceVar (IV r) (IC r))) :
    BaseLayoutNumericConjugacy.Triple :=
  (encode z.conjugator, encode z.source, encode z.target)

omit [DecidableEq I] [DecidableEq K] in
theorem niceConj_exact (hT : ∀ k, wordAt T (encode k) = (r k).map encode) (q : IV r ⊕ IC r) :
    niceConj (T, encode j) (encode q) = niceCodeTriple r (niceConjugacy (conjugacy r j) q) := by
  cases q with
  | inl v =>
    change niceConj (T, encode j) (left (encode v)) = _
    simp only [niceConj, branch_left, niceConj₀]
    rfl
  | inr k =>
    change niceConj (T, encode j) (right (encode k)) = _
    simp only [niceConj, branch_right, niceConj₁, conjugacyCode_exact r T j hT k]
    rfl

set_option maxSynthPendingDepth 30 in
theorem rowWords_exact [DecidableEq (IC r)] (hT : ∀ k, wordAt T (encode k) = (r k).map encode)
    (q : RX r) :
    rowWords (T, encode j) (encode q) =
      ((compiledOrder (linearOrder r j) (conjugacy r j)).letters q).map encode := by
  rcases q with (q | q) | ⟨k, i⟩
  · change rowWords (T, encode j) (left (left (encode q))) = _
    simp only [rowWords, branch_left, niceRow, initialRow_exact r T j q, List.map_map]
    rcases q with ⟨_, _⟩ | _ <;> rfl
  · change rowWords (T, encode j) (left (right (encode q))) = _
    simp only [rowWords, branch_left, niceRow, branch_right, niceSynth_exact r T j hT q]
    rfl
  · change rowWords (T, encode j) (right (Nat.pair (encode k) i)) = _
    simp only [rowWords, branch_right, extraRows, Nat.unpair_pair, niceConj_exact r T j hT k]
    fin_cases i <;> rfl

theorem rowRhs_exact [DecidableEq (IC r)] (q : RX r) :
    rowRhs (encode q) = (compile (rowLayout r j) (conjugacy r j)).rhs q := by
  rcases q with ((⟨i, l⟩ | u) | q) | ⟨k, i⟩
  · change rowRhs (left (left (left (Nat.pair (encode i) (encode l))))) = false
    simp [rowRhs]
  · change rowRhs (left (left (right (encode u)))) = true
    simp [rowRhs]
  · change rowRhs (left (right (encode q))) = false
    simp [rowRhs]
  · change rowRhs (right (Nat.pair (encode k) i)) = false
    simp [rowRhs]

set_option maxSynthPendingDepth 30 in
theorem row_exact [DecidableEq (IC r)] (hT : ∀ k, wordAt T (encode k) = (r k).map encode)
    (q : RX r) :
    row (T, encode j) (encode q) =
      (((compiledOrder (linearOrder r j) (conjugacy r j)).letters q).map encode,
        (compile (rowLayout r j) (conjugacy r j)).rhs q) :=
  Prod.ext (rowWords_exact r T j hT q) (rowRhs_exact r j q)

end Exact

end Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericRows
