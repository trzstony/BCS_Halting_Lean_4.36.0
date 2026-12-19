module

public import Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSCandidate
public import Papers.LowTotalDegree.BCSHalting.PrimitiveMatrixWord
public import Papers.LowTotalDegree.BCSHalting.RationalSOSCheckerRecursion
import Mathlib.Tactic

/-! Formal recursion-theoretic totality of the concrete certificate search
on computably supplied requests under the actual displacement bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixSOSComputable

open Primrec PrimitiveMatrixWord RationalSOSWordChecker RationalSOSCheckerRecursion
open MatrixRationalSOSSearch MatrixRationalSOSCandidate RationalSOSWordSearch
open PrimitiveGaussianCodes (RatCode)
open HaltingGroupWitness (Word wordInverse)

variable {I A : Type} [Primcodable I] [Primcodable A]

theorem monomial_rec : Primrec (monomial (I := I)) :=
  list_cons.comp (Primrec.id.pair (const PrimitiveGaussianCodes.oneG)) (const [])

theorem rawDefect_rec : Primrec (rawDefect (I := I)) := by
  have hd : Primrec fun w : Word I => monomial [] ++ polynomialNeg (monomial w) :=
    list_append.comp (const (monomial [])) (neg_rec.comp monomial_rec)
  exact (mul_rec List.append list_append).comp
    ((star_rec wordInverse wordInverse_rec).comp hd) hd

theorem rawCandidate_rec (S : A → List (Word I)) (w : A → Word I) (C β : A → RatCode)
    (hS : Primrec S) (hw : Primrec w) (hC : Primrec C) (hβ : Primrec β) :
    Primrec fun a => rawCandidate (S a) (w a) (C a) (β a) := by
  have hener : Primrec fun a => (S a).flatMap rawDefect :=
    list_flatMap hS (rawDefect_rec.comp snd).to₂
  exact list_append.comp (list_append.comp (scale_rec.comp hC hener)
    (neg_rec.comp (rawDefect_rec.comp hw))) <|
      scale_rec.comp (PrimitiveGaussianRecursion.mulCode_rec.comp hβ (const (1, 0, 1)))
        (const (monomial []))

variable [Finite I]

theorem matrixAcceptedAt_rec (n : ℕ) (label : I → MatrixMachineWitness.Letter n) :
    Primrec₂ (acceptedAt (eqWord n label) List.append wordInverse) :=
  acceptedAt_rec _ _ _ (eqWord_rec n label) list_append wordInverse_rec

theorem certificate_computable (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (S : A → List (Word I)) (w : A → Word I) (C β : A → RatCode)
    (hS : Primrec S) (hw : Primrec w) (hC : Primrec C) (hβ : Primrec β)
    (hpos : ∀ a, 0 < PrimitiveGaussianCodes.ratValue (β a))
    (hbound : ∀ a, DisplacementBound n label (S a) (w a) (C a)) :
    Computable fun a => certificate n label (S a) (w a) (C a) (β a) (hpos a) (hbound a) := by
  let target := fun a => rawCandidate (S a) (w a) (C a) (β a)
  have ht : Primrec target := rawCandidate_rec S w C β hS hw hC hβ
  let he := fun a => exists_accepted_matrix n label (target a)
    (rawCandidate_has_certificate n label (S a) (w a) (C a) (β a) (hpos a) (hbound a))
  have hfind : Computable fun a => findIndex (eqWord n label) List.append wordInverse (target a)
      (he a) :=
    computable_findIndex _ _ _ target he
      (((matrixAcceptedAt_rec n label).comp (ht.comp fst) snd).to_comp)
  have hdec : Primrec fun k : ℕ => (Encodable.decode k).getD ([] : Certificate (Word I)) :=
    option_getD.comp Primrec.decode (const [])
  exact hdec.to_comp.comp hfind

end Papers.LowTotalDegree.BCSHalting.MatrixSOSComputable
