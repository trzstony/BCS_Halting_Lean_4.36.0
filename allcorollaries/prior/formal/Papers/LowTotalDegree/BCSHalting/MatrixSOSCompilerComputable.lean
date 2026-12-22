module

public import Papers.LowTotalDegree.BCSHalting.MatrixSOSEffectiveCertificate
public import Papers.LowTotalDegree.BCSHalting.MatrixSOSComputable
import Mathlib.Tactic

/-! Collecting the proof words and emitting the chosen rational tolerance
also preserve the formal computability of the certificate compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixSOSCompilerComputable

open Primrec PrimitiveMatrixWord RationalSOSWordChecker RationalSOSCheckerRecursion
open MatrixRationalSOSSearch MatrixRationalSOSCandidate MatrixSOSRelatorTests
open MatrixSOSEffectiveCertificate MatrixSOSComputable
open PrimitiveGaussianCodes (RatCode)
open HaltingGroupWitness (Word wordInverse)

variable {I A : Type} [Primcodable I] [Primcodable A]

theorem difference_rec : Primrec₂ (difference (I := I)) :=
  list_append.comp ((expand_rec List.append wordInverse list_append wordInverse_rec).comp snd)
    (neg_rec.comp fst)

private theorem filter_rec {B : Type} [Primcodable B] (p : A → B → Bool) (hp : Primrec₂ p) :
    Primrec₂ (fun a (l : List B) => l.filter (p a)) := by
  let f := fun a (b : B) (l : List B) => bif p a b then b :: l else l
  have hF : Primrec₂ fun a : A × List B => fun b : B × List B => f a.1 b.1 b.2 :=
    to₂ <| Primrec.cond (hp.comp (fst.comp fst) (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  apply (list_foldr snd (const []) hF).of_eq
  rintro ⟨a, l⟩
  induction l with
  | nil => rfl
  | cons b l ih =>
    change f a b ((l.foldr (f a) [])) = _
    rw [ih]
    cases hb : p a b <;> simp [f, hb]

private abbrev Mono (I : Type) := Word I × PrimitiveGaussianCodes.Code

theorem tests_rec (eq : Word I → Word I → Bool) (he : Primrec₂ eq) :
    Primrec (tests eq) := by
  have h : Primrec₂ fun a b : Mono I => eq a.1 b.1 :=
    (he.comp (fst.comp fst) (fst.comp snd)).to₂
  have hh : Primrec (pairs eq) :=
    list_flatMap .id <| to₂ <|
      list_map ((filter_rec (fun a b : Mono I => eq a.1 b.1) h).comp snd fst)
      (to₂ ((fst.comp (snd.comp fst)).pair (fst.comp snd)))
  exact list_map hh ((list_append.comp (fst.comp snd) (wordInverse_rec.comp (snd.comp snd))).to₂)

theorem mass_rec : Primrec mass := by
  have f : Primrec fun u : RatCode => u.1 + u.2.1 := nat_add.comp fst (fst.comp snd)
  refine (nat_add.comp (f.comp fst) (f.comp snd)).of_eq fun _ => rfl

theorem massBound_rec : Primrec (massBound (I := I)) :=
  list_sum (list_map .id ((mass_rec.comp (snd.comp snd)).to₂))

theorem toleranceCode_rec : Primrec₂ (toleranceCode (I := I)) := by
  have h : Primrec fun q : RatCode × Poly (Word I) => 4 * (massBound q.2 + 1) - 1 :=
    nat_sub.comp (nat_mul.comp (const 4) (succ.comp (massBound_rec.comp snd))) (const 1)
  exact PrimitiveGaussianRecursion.mulCode_rec.comp fst ((const 1).pair ((const 0).pair h))

variable [Finite I]

theorem compile_computable (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : A → List (Word I)) (w : A → Word I) (C β : A → RatCode)
    (hS : Primrec S) (hw : Primrec w) (hC : Primrec C) (hβ : Primrec β)
    (hpos : ∀ a, 0 < PrimitiveGaussianCodes.ratValue (β a))
    (hbound : ∀ a, DisplacementBound n label (S a) (w a) (C a)) :
    Computable fun a => compile n label (S a) (w a) (C a) (β a) (hpos a) (hbound a) := by
  have hc := certificate_computable n label S w C β hS hw hC hβ hpos hbound
  have ht := rawCandidate_rec S w C β hS hw hC hβ
  have hd := difference_rec.to_comp.comp ht.to_comp hc
  exact ((tests_rec (eqWord n label) (eqWord_rec n label)).to_comp.comp hd).pair
    (toleranceCode_rec.to_comp.comp hβ.to_comp hd)

end Papers.LowTotalDegree.BCSHalting.MatrixSOSCompilerComputable
