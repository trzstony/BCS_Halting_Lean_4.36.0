module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalWords
public import Mathlib.Computability.RE
import Mathlib.Tactic

/-! Formal computability of bounded word enumeration and the globally
fixed first-shortest names in finite matrix-group alphabets. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability

open Primrec PrimitiveMatrixWord ExecutableTrueIdentities MatrixRationalSOSSearch
open MatrixMachineWitness PrecisionCanonicalWords
open HaltingGroupWitness (Word wordInverse)

theorem exactWords_rec {B : Type} [Primcodable B] : Primrec₂ (@exactWords B) := by
  have hStep : Primrec₂ fun a : List B => fun st : ℕ × List (List B) =>
      a.flatMap fun b => st.2.map (b :: ·) :=
    to₂ <| list_flatMap fst <| to₂ <|
      list_map (snd.comp (snd.comp fst)) ((list_cons.comp (snd.comp fst) snd).to₂)
  refine (nat_rec (const [[]]) hStep).of_eq fun a k => ?_
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun b => a.flatMap fun v => b.map (v :: ·)) ih

theorem boundedWords_rec {B : Type} [Primcodable B] : Primrec₂ (@boundedWords B) :=
  list_flatMap (list_range.comp (succ.comp snd)) ((exactWords_rec.comp (fst.comp fst) snd).to₂)

private theorem find_rec {A B : Type} [Primcodable A] [Primcodable B]
    (f : A → List B) (p : A → B → Bool) (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) := by
  let step := fun (a : A) (b : B) (o : Option B) => bif p a b then some b else o
  have hs : Primrec₂ fun a (b : B × Option B) => step a b.1 b.2 :=
    to₂ <| Primrec.cond (hp.comp fst (fst.comp snd))
      (option_some.comp (fst.comp snd)) (snd.comp snd)
  apply (list_foldr hf (const none) hs).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih =>
    change step a b (List.foldr (step a) none l) = _
    rw [ih]
    cases he : p a b <;> simp [step, he]

variable {I : Type} [Primcodable I]

theorem relabel_rec [Finite I] {n : ℕ} (label : I → Letter n) : Primrec (relabel label) :=
  list_map .id (((dom_finite label).comp (fst.comp snd)).pair (snd.comp snd))

theorem matches_rec [Finite I] (n : ℕ) (label : I → Letter n) : Primrec₂ (wordMatches n label) := by
  have ht : Primrec (ExecutableMatrixWord.trueWord n) := by
    refine (trueWord_relabel_rec n (id (α := Letter n))).of_eq fun w => ?_
    have hi : relabel id w = w := by
      induction w with
      | nil => rfl
      | cons a w ih => cases a; simp [relabel] at ih ⊢
    rw [hi]
  exact ht.comp (list_append.comp ((relabel_rec label).comp snd) (wordInverse_rec.comp fst))

variable [Fintype I]

theorem atLength_rec (n : ℕ) (label : I → Letter n) :
    Primrec₂ (atLength n label) :=
  find_rec _ _ (exactWords_rec.comp (const _) snd)
    ((matches_rec n label).comp (fst.comp fst) snd).to₂

theorem name_computable {A : Type} [Primcodable A] (n : ℕ) (label : I → Letter n)
    (target : A → Word (Letter n)) (ht : Computable target)
    (h : ∀ a, ∃ w, actual n (relabel label w) = actual n (target a)) :
    Computable fun a => name n label (target a) (h a) := by
  have ha : Computable fun z : A × ℕ => atLength n label (target z.1) z.2 :=
    (atLength_rec n label).to_comp.comp (ht.comp Computable.fst) Computable.snd
  have hfind : Computable fun a => chosenLength n label (target a) (h a) := by
    apply Computable.find
    exact ((option_isSome.to_comp.comp ha).of_eq fun z => by simp).computablePred
  exact option_getD.to_comp.comp ((atLength_rec n label).to_comp.comp ht hfind)
    (Computable.const [])

end Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability
