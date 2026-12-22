module

public import Papers.LowTotalDegree.BCSHalting.AbstractSOSCompiler
import Mathlib.Tactic

/-! Finite equality queries and the terminating unbounded search are
computable for any total computable word-problem procedure. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AbstractSOSComputable

open Computable AbstractSOSListComputable RationalSOSWordChecker RationalSOSWordSearch
open PrimitiveMatrixWord RationalSOSCheckerRecursion MatrixSOSCompilerComputable
open MatrixSOSComputable MatrixRationalSOSCandidate MatrixSOSRelatorTests AbstractSOSCompiler
open HaltingGroupWitness (Word wordInverse value)
open PrimitiveGaussianCodes (Code RatCode ratValue zeroG)

variable {I A G : Type} [Primcodable I] [Primcodable A] [Group G]

private abbrev Mono (I : Type) := Word I × Code

section

variable {W : Type} [Primcodable W]

private def coeffStep (eq : W → W → Bool) (w : W) (z : (W × Code) × Code) : Code :=
  bif eq z.1.1 w then PrimitiveGaussianCodes.add z.1.2 z.2 else z.2

private def coeffFold (eq : W → W → Bool) (w : W) (p : Poly W) : Code :=
  p.foldr (fun gc acc => coeffStep eq w (gc, acc)) zeroG

omit [Primcodable W] in
private theorem coeffFold_eq (eq : W → W → Bool) (w : W) (p : Poly W) :
    coeffFold eq w p = coeffAt eq w p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨g, c⟩
    unfold coeffFold at ih ⊢
    simp only [List.foldr_cons, ih, coeffAt]
    unfold coeffStep
    cases eq g w <;> rfl


private theorem coeffStep_comp (eq : W → W → Bool) (he : Computable₂ eq) :
    Computable₂ (coeffStep eq) := by
  have test : Computable fun z : W × ((W × Code) × Code) => eq z.2.1.1 z.1 :=
    he.comp (fst.comp (fst.comp snd)) fst
  have tally : Computable fun z : W × ((W × Code) × Code) =>
      PrimitiveGaussianCodes.add z.2.1.2 z.2.2 :=
    PrimitiveGaussianRecursion.add_rec.to_comp.comp (snd.comp (fst.comp snd)) (snd.comp snd)
  exact (Computable.cond test tally (snd.comp snd)).to₂

private theorem coeffStepLift_comp (eq : W → W → Bool) (he : Computable₂ eq) :
    Computable₂ (fun (z : W × Poly W) (v : (W × Code) × Code) => coeffStep eq z.1 v) :=
  ((coeffStep_comp eq he).comp (fst.comp fst) snd).to₂

private theorem coeffFold_comp (eq : W → W → Bool) (he : Computable₂ eq) :
    Computable fun z : W × Poly W => coeffFold eq z.1 z.2 :=
  list_foldr snd (const zeroG) (coeffStepLift_comp eq he)

theorem coeffAt_comp (eq : W → W → Bool) (he : Computable₂ eq) :
    Computable₂ (coeffAt eq) := by
  change Computable fun z : W × Poly W => coeffAt eq z.1 z.2
  refine Computable.of_eq (coeffFold_comp eq he) ?_
  exact fun z => coeffFold_eq eq z.1 z.2

theorem polynomialZero_comp (eq : W → W → Bool) (he : Computable₂ eq) :
    Computable (polynomialZero eq) :=
  list_all .id (PrimitiveGaussianRecursion.isZero_rec.to_comp.comp
    ((coeffAt_comp eq he).comp (fst.comp snd) fst)).to₂

end

theorem accepts_comp (eq : Word I → Word I → Bool) (he : Computable₂ eq) :
    Computable₂ (accepts eq List.append wordInverse) :=
  Primrec.and.to_comp.comp
    ((Primrec.list_all Primrec.snd
      (PrimitiveGaussianRecursion.ratNonneg_rec.comp
        (Primrec.fst.comp Primrec.snd)).to₂).to_comp)
    ((polynomialZero_comp eq he).comp <|
      (difference_rec (I := I)).to_comp)

theorem acceptedAt_comp (eq : Word I → Word I → Bool) (he : Computable₂ eq) :
    Computable₂ (acceptedAt eq List.append wordInverse) := by
  have p : Computable fun z : (Poly (Word I) × ℕ) × Certificate (Word I) =>
      accepts eq List.append wordInverse z.1.1 z.2 :=
    (accepts_comp eq he).comp (fst.comp fst) snd
  apply (option_casesOn (Primrec.decode.to_comp.comp snd) (const false) p.to₂).of_eq
  intro z
  unfold acceptedAt
  cases Encodable.decode (α := Certificate (Word I)) z.2 <;> rfl

set_option maxHeartbeats 800000 in
-- Elaborating the nested list traversals requires reduction through the encoded product types.
theorem tests_comp (eq : Word I → Word I → Bool) (he : Computable₂ eq) :
    Computable (tests eq) := by
  have h : Computable₂ fun a b : Mono I => eq a.1 b.1 :=
    (he.comp (fst.comp fst) (fst.comp snd)).to₂
  have hf : Computable fun z : Mono I × Poly (Word I) => z.2.filter (fun b => eq z.1.1 b.1) :=
    list_filter snd (h.comp (fst.comp fst) snd).to₂
  have hp : Computable (pairs eq) :=
    list_flatMap .id <| .to₂ <|
      list_map (hf.comp (snd.pair fst))
        (.to₂ ((fst.comp (snd.comp fst)).pair (fst.comp snd)))
  exact list_map hp
    ((Primrec.list_append.to_comp.comp (fst.comp snd)
      (wordInverse_rec.to_comp.comp (snd.comp snd))).to₂)

theorem eqOfWordProblem_comp (decideIdentity : Word I → Bool)
    (hd : Computable decideIdentity) : Computable₂ (eqOfWordProblem decideIdentity) :=
  hd.comp (Primrec.list_append.to_comp.comp fst (wordInverse_rec.to_comp.comp snd))

theorem compile_computable (gen : I → G) (hgen : Function.Surjective (value gen))
    (eq : Word I → Word I → Bool) (he : ∀ u v, eq u v = true ↔ value gen u = value gen v)
    (heComp : Computable₂ eq) (S : A → List (Word I)) (w : A → Word I) (C β : A → RatCode)
    (hS : Primrec S) (hw : Primrec w) (hC : Primrec C) (hβ : Primrec β)
    (hpos : ∀ a, 0 < ratValue (β a))
    (hbound : ∀ a, DisplacementBound gen (S a) (w a) (C a)) :
    Computable fun a => compile gen hgen eq he (S a) (w a) (C a) (β a) (hpos a) (hbound a) := by
  let target := fun a => rawCandidate (S a) (w a) (C a) (β a)
  have ht : Computable target := (rawCandidate_rec S w C β hS hw hC hβ).to_comp
  let hex := fun a =>
    AbstractSOSCompiler.exists_accepted gen hgen eq he (S a) (w a) (C a) (β a) (hpos a) (hbound a)
  have hfind : Computable fun a => findIndex eq List.append wordInverse (target a) (hex a) :=
    computable_findIndex _ _ _ target hex ((acceptedAt_comp eq heComp).comp (ht.comp fst) snd)
  have hdec : Computable fun k : ℕ => (Encodable.decode k).getD ([] : Certificate (Word I)) :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const [])).to_comp
  have hd := difference_rec.to_comp.comp ht (hdec.comp hfind)
  exact ((tests_comp eq heComp).comp hd).pair (toleranceCode_rec.to_comp.comp hβ.to_comp hd)

end Papers.LowTotalDegree.BCSHalting.AbstractSOSComputable
