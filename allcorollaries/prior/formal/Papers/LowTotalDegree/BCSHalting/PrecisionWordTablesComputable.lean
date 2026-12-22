module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFiniteCompiler
public import Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability
public import Papers.LowTotalDegree.BCSHalting.PrecisionGateComputability
public import Papers.LowTotalDegree.BCSHalting.ComputableListMap
import Mathlib.Tactic

/-! The unbounded canonical group names and the finite tables built from
them are total computable in the fixed matrix rank. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionWordTablesComputable

open Primrec
open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch MatrixSOSKazhdanInputs
open PrecisionCanonicalWords PrecisionTransvectionLists PrecisionConjugationTests
open PrecisionFiniteCompiler PrecisionWordComputability PrimitiveMatrixWord
open HaltingGroupWitness (Word wordInverse)

theorem trueWord_rec (n : ℕ) : Primrec (ExecutableMatrixWord.trueWord n) := by
  refine (trueWord_relabel_rec n (id (α := Letter n))).of_eq fun w => ?_
  have hi : relabel id w = w := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a; simp [relabel] at ih ⊢
  rw [hi]

theorem trueIdentities_rec (n : ℕ) : Primrec (ExecutableTrueIdentities.trueIdentities n) :=
  PrecisionGateComputability.filter_rec _ _ (boundedWords_rec.comp (const _) .id)
    ((trueWord_rec n).comp snd).to₂

theorem canonicalP_computable (n : ℕ) : Computable (canonicalP n) :=
  name_computable n (pLabel n) (relabel (pLabel n)) (relabel_rec (pLabel n)).to_comp
    (fun w => ⟨w, rfl⟩)

theorem selected_computable_from_products {E : Type} [Primcodable E] (n : ℕ)
    (P : E → List (Word (PLetter n))) (hP : Computable P) (lambda : List (Word (PLetter n))) :
    Computable fun e =>
      let l := P e ++ lambda ++ generators n
      (l ++ l.map wordInverse).map (canonicalP n) := by
  have h₀ : Computable fun e => P e ++ lambda ++ generators n :=
    Computable.list_append.comp (Computable.list_append.comp hP (Computable.const lambda))
      (Computable.const (generators n))
  have h₁ : Primrec fun l : List (Word (PLetter n)) => l.map wordInverse :=
    list_map .id ((wordInverse_rec.comp snd).to₂)
  have h₂ : Computable fun e =>
      let l := P e ++ lambda ++ generators n
      l ++ l.map wordInverse :=
    Computable.list_append.comp h₀ (h₁.to_comp.comp h₀)
  exact ComputableListMap.list_map _ _ [] h₂ ((canonicalP_computable n).comp Computable.snd).to₂

theorem target_rec (n : ℕ) : Primrec₂ (target n) := by
  have hg : Primrec fun z : Word (PLetter n) × HLetter n => relabel (pLabel n) z.1 :=
    (relabel_rec (pLabel n)).comp fst
  have hs : Primrec fun z : Word (PLetter n) × HLetter n => [(hLabel n z.2, false)] :=
    list_cons.comp (((dom_finite (hLabel n)).comp snd).pair (const false)) (const [])
  exact list_append.comp (list_append.comp hg hs) (wordInverse_rec.comp hg)

theorem conjugateWord_computable (n : ℕ) : Computable₂ (conjugateWord n) := by
  exact (name_computable n (hLabel n) (fun z : Word (PLetter n) × HLetter n => target n z.1 z.2)
    (target_rec n).to_comp (fun z => target_representable n z.1 z.2)).to₂

theorem conjugationTest_computable (n : ℕ) : Computable₂ (conjugationTest n) :=
  Computable.list_append.comp₂ (target_rec n).to_comp
    ((wordInverse_rec.comp (relabel_rec (hLabel n))).to_comp.comp₂ (conjugateWord_computable n))

private theorem hWords_computable {B : Type} [Primcodable B] (n : ℕ)
    (f : Word (PLetter n) → HLetter n → B) (hf : Computable₂ f) :
    Computable fun L : List (Word (PLetter n)) =>
      L.flatMap fun g => (Encodable.sortedUniv (HLetter n)).map (f g) := by
  have hc : Computable fun g : Word (PLetter n) => (Encodable.sortedUniv (HLetter n)).map (f g) :=
    ComputableListMap.list_map _ f (.inr (.inr 0) : HLetter n) (Computable.const _) hf
  have h := ComputableListMap.list_map (fun L : List (Word (PLetter n)) => L)
    (fun _ g => (Encodable.sortedUniv (HLetter n)).map (f g)) []
    Computable.id (hc.comp Computable.snd).to₂
  exact list_flatten.to_comp.comp h

theorem hRequests_computable (n : ℕ) : Computable (hRequests n) :=
  hWords_computable n _ (conjugateWord_computable n)

theorem conjugationTests_computable (n : ℕ) : Computable (conjugationTests n) :=
  hWords_computable n _ (conjugationTest_computable n)

theorem eqWord_rec {I : Type} [Primcodable I] [Finite I] (n : ℕ) (label : I → Letter n) :
    Primrec₂ (eqWord n label) :=
  (trueWord_rec n).comp ((relabel_rec label).comp (list_append.comp fst (wordInverse_rec.comp snd)))

theorem multiplicationTriples_rec (n : ℕ) : Primrec (multiplicationTriples n) := by
  let W := Word (PLetter n)
  let Q := (List W × W) × W
  have hFilter : Primrec fun a : Q => a.1.1.filter fun w =>
      eqWord n (pLabel n) (a.1.2 ++ a.2) w :=
    PrecisionGateComputability.filter_rec _ _ (fst.comp fst) <|
      ((eqWord_rec n (pLabel n)).comp
        (list_append.comp (snd.comp (fst.comp fst)) (snd.comp fst)) snd).to₂
  have hMap : Primrec fun a : Q =>
      (a.1.1.filter (fun w => eqWord n (pLabel n) (a.1.2 ++ a.2) w)).map
        fun w => (a.1.2, a.2, w) :=
    list_map hFilter (((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)).to₂)
  exact list_flatMap .id ((list_flatMap fst hMap.to₂).to₂)

theorem multiplicationTests_rec (n : ℕ) : Primrec (multiplicationTests n) := by
  let W := Word (PLetter n)
  let X := List W × (W × W × W)
  have h : Primrec fun a : X =>
      relabel (pLabel n) (a.2.1 ++ a.2.2.1 ++ wordInverse a.2.2.2) :=
    (relabel_rec (pLabel n)).comp (list_append.comp
      (list_append.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (wordInverse_rec.comp (snd.comp (snd.comp snd))))
  exact list_map (multiplicationTriples_rec n) h.to₂

theorem pOneInP_rec (n : ℕ) : Primrec (@pOneInP n) :=
  list_map .id ((((dom_finite (fun s : POneLetter n => s.val)).comp (fst.comp snd)).pair
    (snd.comp snd)).to₂)

theorem bridgePOne_computable (n : ℕ) : Computable (bridgePOne n) :=
  Computable.list_append.comp (relabel_rec (pOneLabel n)).to_comp
    ((wordInverse_rec.comp (relabel_rec (pLabel n))).to_comp.comp
      ((canonicalP_computable n).comp (pOneInP_rec n).to_comp))

end Papers.LowTotalDegree.BCSHalting.PrecisionWordTablesComputable
