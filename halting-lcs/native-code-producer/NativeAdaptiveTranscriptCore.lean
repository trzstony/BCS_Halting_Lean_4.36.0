import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List

/-! Finite adaptive classical verifier trees. All readers have fixed
computable message/round/randomness bounds, so the accepted transcript
list is computable even though it may be exponentially large. Histories
are local: each prover sees only its own earlier queries and answers.
This layer is independent of quantum matrix evaluation. -/
set_option autoImplicit false
namespace HaltingLCS.NativeAdaptiveTranscript

namespace ComputableList

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem range_map {n : α → ℕ} {g : α → ℕ → β} (hn : Computable n)
    (hg : Computable₂ g) : Computable (fun a => (List.range (n a)).map (g a)) := by
  let step : α → ℕ × List β → List β := fun a q => q.2 ++ [g a q.1]
  have hs : Computable₂ step :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hn (Computable.const ([] : List β)) hs).of_eq ?_
  intro a
  generalize n a = k
  induction k with
  | zero => rfl
  | succ k ih => simp [step, List.range_succ, ih]

theorem map {l : α → List β} {g : α → β → γ} [Inhabited β]
    (hl : Computable l) (hg : Computable₂ g) :
    Computable (fun a => (l a).map (g a)) := by
  have hg' : Computable₂ (fun a i => g a ((l a).getD i default)) :=
    (hg.comp Computable.fst ((Primrec.list_getD (default : β)).to_comp.comp
      (hl.comp Computable.fst) Computable.snd)).to₂
  refine (range_map (Computable.list_length.comp hl) hg').of_eq ?_
  intro a
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    simp [List.getD_eq_getElem?_getD, getElem?_pos (l a) i (by simpa using hj)]

theorem flatten : Primrec (@List.flatten β) := by
  exact (Primrec.list_flatMap Primrec.id (Primrec.snd : Primrec (Prod.snd : List (List β) × List β → List β)).to₂).of_eq
    (fun _ => by simp)

theorem flatMap {l : α → List β} {g : α → β → List γ} [Inhabited β]
    (hl : Computable l) (hg : Computable₂ g) :
    Computable (fun a => (l a).flatMap (g a)) :=
  (flatten.to_comp.comp (map hl hg)).of_eq (fun _ => rfl)

end ComputableList

open Primrec

def tuples (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range m).flatMap fun i => (tuples m k).map (i :: ·)

theorem tuples_rec : Primrec₂ tuples := by
  have hmap : Primrec₂ (fun (q : ℕ × (ℕ × List (List ℕ))) (i : ℕ) =>
      q.2.2.map (i :: ·)) :=
    (list_map (snd.comp (snd.comp fst))
      ((list_cons.comp (snd.comp fst) snd).to₂)).to₂
  exact (Primrec.nat_rec (const ([[]] : List (List ℕ)))
    (list_flatMap (list_range.comp fst) hmap).to₂).of_eq fun m d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        change (List.range m).flatMap (fun i => (_ : List (List ℕ)).map (i :: ·)) = tuples m (d+1)
        rw [ih]
        rfl

theorem tuples_mem {m k : ℕ} {l : List ℕ} :
    l ∈ tuples m k ↔ l.length = k ∧ ∀ x ∈ l, x < m := by
  induction k generalizing l with
  | zero =>
    cases l <;> simp [tuples]
  | succ k ih =>
    cases l with
    | nil => simp [tuples]
    | cons a l =>
      simp only [tuples, List.mem_flatMap,List.mem_range,List.mem_map]
      constructor
      · rintro ⟨i,hi,t,ht,he⟩
        injection he with h1 h2
        subst i; subst t
        obtain ⟨hlen,hlt⟩ := ih.mp ht
        exact ⟨by simp [hlen],fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hi; exact hlt x hx⟩
      · rintro ⟨hlen,hlt⟩
        refine ⟨a,hlt a (by simp),l,ih.mpr ⟨by simpa using hlen,fun x hx => hlt x (by simp [hx])⟩,rfl⟩

abbrev Input := List Bool
abbrev Query := ℕ × ℕ -- prover number, visible question token
abbrev Prefix := Input × ℕ × List ℕ -- input, private seed, earlier answers
abbrev History := List (ℕ × ℕ) -- earlier visible question/answer pairs for one prover
abbrev Event := ℕ × ℕ × ℕ -- local history index, prover number, answer

structure Verifier where
  provers : Input → ℕ
  seedBits : Input → ℕ
  rounds : Input → ℕ
  answerBits : Input → ℕ
  query : Prefix → Query
  accept : Prefix → Bool
  provers_comp : Computable provers
  seedBits_comp : Computable seedBits
  rounds_comp : Computable rounds
  answerBits_comp : Computable answerBits
  query_comp : Computable query
  accept_comp : Computable accept

namespace Verifier

def seedCount (V : Verifier) (w : Input) := 2 ^ V.seedBits w
def answerCount (V : Verifier) (w : Input) := 2 ^ V.answerBits w

theorem seedCount_comp (V : Verifier) : Computable V.seedCount :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (const 2) Primrec.id).to_comp.comp V.seedBits_comp

theorem answerCount_comp (V : Verifier) : Computable V.answerCount :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (const 2) Primrec.id).to_comp.comp V.answerBits_comp

def prefixAt (p : Prefix) (i : ℕ) : Prefix := (p.1,p.2.1,p.2.2.take i)

theorem prefixAt_rec : Primrec₂ prefixAt :=
  ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (Primrec.list_take.comp snd (snd.comp (snd.comp fst))))).to₂

def answerAt (p : Prefix) (i : ℕ) : ℕ := p.2.2.getD i 0

theorem answerAt_rec : Primrec₂ answerAt :=
  ((list_getD 0).comp (snd.comp (snd.comp fst)) snd).to₂

def localHistory (V : Verifier) (p : Prefix) (who : ℕ) : History :=
  ((List.range p.2.2.length).map fun j =>
    let q := V.query (prefixAt p j)
    if q.1 = who then [(q.2,answerAt p j)] else []).flatten

theorem localHistory_comp (V : Verifier) : Computable₂ V.localHistory := by
  let T := Prefix × ℕ
  have hn : Computable (fun p : T => p.1.2.2.length) :=
    (list_length.comp (snd.comp (snd.comp fst))).to_comp
  let Q := T × ℕ
  have hq : Computable (fun p : Q => V.query (prefixAt p.1.1 p.2)) :=
    V.query_comp.comp (prefixAt_rec.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hwho : Computable (fun p : Q => p.1.2) := Computable.snd.comp Computable.fst
  have ha : Computable (fun p : Q => answerAt p.1.1 p.2) :=
    answerAt_rec.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
  have htest := Primrec.beq.to_comp.comp (Computable.fst.comp hq) hwho
  have hpair : Computable (fun p : Q => [((V.query (prefixAt p.1.1 p.2)).2, answerAt p.1.1 p.2)]) :=
    Computable.list_cons.comp ((Computable.snd.comp hq).pair ha) (Computable.const [])
  have hm : Computable₂ (fun (p : T) (j : ℕ) =>
      let q := V.query (prefixAt p.1 j)
      if q.1 = p.2 then [(q.2,answerAt p.1 j)] else []) := by
    refine ((Computable.cond htest hpair (Computable.const [])).of_eq (g := fun p : Q =>
      if (V.query (prefixAt p.1.1 p.2)).1 = p.1.2 then
        [((V.query (prefixAt p.1.1 p.2)).2, answerAt p.1.1 p.2)] else []) ?_).to₂
    intro p
    by_cases h : (V.query (prefixAt p.1.1 p.2)).1 = p.1.2 <;> simp [h]
  exact (ComputableList.flatten.to_comp.comp (ComputableList.range_map hn hm)).to₂

def event (V : Verifier) (p : Prefix) (i : ℕ) : Event :=
  let pre := prefixAt p i
  let q := V.query pre
  let hist := V.localHistory pre q.1
  (Encodable.encode (q.1,hist,q.2), q.1, answerAt p i)

theorem event_comp (V : Verifier) : Computable₂ V.event := by
  let T := Prefix × ℕ
  have hp : Computable (fun p : T => prefixAt p.1 p.2) := prefixAt_rec.to_comp
  have hq := V.query_comp.comp hp
  have hh := V.localHistory_comp.comp hp (Computable.fst.comp hq)
  exact (((Primrec.encode.to_comp.comp
    ((Computable.fst.comp hq).pair (hh.pair (Computable.snd.comp hq)))).pair
      ((Computable.fst.comp hq).pair answerAt_rec.to_comp))).to₂

def path (V : Verifier) (p : Prefix) : List Event :=
  ((List.range p.2.2.length).map (V.event p)).reverse

theorem path_comp (V : Verifier) : Computable V.path :=
  Computable.list_reverse.comp
    (ComputableList.range_map (list_length.comp (snd.comp snd)).to_comp V.event_comp)

def acceptedForSeed (V : Verifier) (p : Input × ℕ) : List (List Event) :=
  (tuples (V.answerCount p.1) (V.rounds p.1)).flatMap fun l =>
    if V.accept (p.1,p.2,l) then [V.path (p.1,p.2,l)] else []

end Verifier
end HaltingLCS.NativeAdaptiveTranscript

#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.event_comp
#print axioms HaltingLCS.NativeAdaptiveTranscript.Verifier.path_comp
