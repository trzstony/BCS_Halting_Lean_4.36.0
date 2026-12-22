module

public import Papers.LowTotalDegree.BCSHalting.PrecisionWordComputability
public import Papers.LowTotalDegree.BCSHalting.PrecisionCircuitPrograms
public import Papers.LowTotalDegree.BCSHalting.PrecisionPOneWords
import Mathlib.Tactic

/-! Compute the exact elementary word for a finite polynomial, retaining
the triangle compiler's multiplication-by-commutator syntax. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveTransvectionWords

open Primrec PrimitiveMatrixWord MatrixGroupWords MatrixGroupGeneration MatrixMachineWitness
open PrecisionGateLists PrecisionTransvectionLists PrecisionPOneWords
open PrecisionWordComputability MatrixSOSKazhdanInputs
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (Word wordInverse)

theorem wordComm_rec {I : Type} [Primcodable I] : Primrec₂ (wordComm (I := I)) :=
  list_append.comp (list_append.comp (list_append.comp fst snd) (wordInverse_rec.comp fst))
    (wordInverse_rec.comp snd)

theorem curry_finite_left {I A B : Type} [Finite I] [Primcodable I] [Primcodable A] [Primcodable B]
    {f : I → A → B} (h : ∀ i, Primrec (f i)) : Primrec₂ f := by
  classical
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have h₀ := (fin_curry₁ (f := fun i a => f (e.symm i) a)).mpr (fun i => h (e.symm i))
  have hp : Primrec fun z : I × A => f (e.symm (e z.1)) z.2 :=
    h₀.comp ((dom_finite e).comp fst) snd
  exact hp.to₂.of_eq fun i a => congrArg (fun j => f j a) (e.symm_apply_apply i)

variable {I : Type} [Primcodable I]
  (one : (i j : Fin 3) → i ≠ j → I) (var : (i j : Fin 3) → i ≠ j → Generator → I)

abbrev Table (I : Type) := Fin 3 → Fin 3 → Word I

private theorem entry_rec (i j : Fin 3) : Primrec fun T : Table I => T i j :=
  fin_app.comp (fin_app.comp .id (const i)) (const j)

private theorem table_rec {A : Type} [Primcodable A] {f : A → Table I}
    (h : ∀ i j, Primrec fun a => f a i j) : Primrec f := by
  have h₁ (i : Fin 3) : Primrec fun a => f a i :=
    fin_curry.mpr ((fin_curry₁ (f := fun j a => f a i j)).mpr (h i)).swap
  exact fin_curry.mpr ((fin_curry₁ (f := fun i a => f a i)).mpr h₁).swap

def monoBase : Table I := fun i j => if h : i ≠ j then [(one i j h, false)] else []

def monoStep (g : Generator) (T : Table I) : Table I := fun i j =>
  if i ≠ j then
    let k := MatrixGroupWords.third i j
    wordComm [(var i k (ne_third_left i j) g, false)] (T k j)
  else []

def monomialWords (m : List Generator) : Table I :=
  m.foldr (monoStep var) (monoBase one)

omit [Primcodable I] in
theorem monomialWords_exact (m : List Generator) (i j : Fin 3) (hij : i ≠ j) :
    monomialWords one var m i j = expressionWord one var (monomialExpr m) i j hij := by
  induction m generalizing i j with
  | nil => simp [monomialWords, monoBase, monomialExpr, expressionWord, hij]
  | cons g m ih =>
    change monoStep var g (monomialWords one var m) i j = _
    simp only [monoStep, ite_eq_left hij, monomialExpr, expressionWord]
    rw [ih _ _ (ne_third_right i j)]

private theorem monoStep_rec : Primrec₂ (monoStep var) := by
  apply table_rec
  intro i j
  by_cases h : i ≠ j
  · let k := MatrixGroupWords.third i j
    let _ : Finite Generator := Finite.of_injective generatorCode generatorCode.injective
    have hG : Primrec fun g : Generator => [(var i k (ne_third_left i j) g, false)] :=
      dom_finite _
    apply (wordComm_rec.comp (hG.comp fst) ((entry_rec k j).comp snd)).of_eq
    intro a
    simp [monoStep, h, k]
  · exact (const []).of_eq fun a => by simp [monoStep, h]

theorem monomialWords_rec : Primrec (monomialWords one var) :=
  list_foldr .id (const (monoBase one))
    (((monoStep_rec var).comp (fst.comp snd) (snd.comp snd)).to₂)

def polynomialWords (p : P) (i j : Fin 3) : Word I :=
  (p.flatMap fun m => monomialWords one var m i j) ++
    (monoBase one i j ++ wordInverse (monoBase one i j))

omit [Primcodable I] in
theorem polynomialWords_exact (p : P) (i j : Fin 3) (hij : i ≠ j) :
    polynomialWords one var p i j = expressionWord one var (polynomialExpr p) i j hij := by
  induction p with
  | nil => simp [polynomialWords, polynomialExpr, RelatorExpr.sum, expressionWord,
      monoBase, hij]
  | cons m p ih =>
    simp only [polynomialWords, List.flatMap_cons, List.append_assoc, polynomialExpr,
      List.map_cons, RelatorExpr.sum, expressionWord]
    rw [monomialWords_exact one var m i j hij]
    exact congrArg (expressionWord one var (monomialExpr m) i j hij ++ ·) ih

theorem polynomialWords_rec (i j : Fin 3) : Primrec fun p => polynomialWords one var p i j :=
  list_append.comp (list_flatMap .id <|
    (((entry_rec i j).comp (monomialWords_rec one var)).comp snd).to₂) (const _)

theorem elementaryWord_rec (n : ℕ) : Primrec₂ (elementaryWord n) := by
  apply curry_finite_left
  intro ij
  let e := triangle ij.val.1 ij.val.2 (PrecisionTransvectionLists.third ij.val.1 ij.val.2)
    ij.property (third_ne_left ij.property).symm (third_ne_right ij.property).symm
  let one (i j : Fin 3) (hij : i ≠ j) : PLetter n := (⟨(e i, e j), e.injective.ne hij⟩, 0)
  let var (i j : Fin 3) (hij : i ≠ j) (g : Generator) : PLetter n :=
    (⟨(e i, e j), e.injective.ne hij⟩, variableIndex g)
  exact (polynomialWords_rec one var 0 1).of_eq
    (fun a => polynomialWords_exact one var a 0 1 (by decide))

def complementPolynomial (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (a : P) : Word (POneLetter (n + 1)) :=
  let e := complement n hi hj hij
  polynomialWords
    (fun _u v h => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij v) 0)
    (fun _u v h g => localLetter (n + 1) (e.injective.ne h) (complement_nonzero n hi hj hij v)
      (variableIndex g)) a 0 1

theorem complementPolynomial_exact (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (a : P) :
    complementPolynomial n hi hj hij a = complementWord n hi hj hij (polynomialExpr a) :=
  polynomialWords_exact _ _ a 0 1 (by decide)

theorem complementPolynomial_rec (n : ℕ) {i j : Fin ((n + 1) + 3)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) : Primrec (complementPolynomial n hi hj hij) :=
  polynomialWords_rec _ _ 0 1

theorem pOneWord_rec (n : ℕ) {i j : Fin ((n + 1) + 3)} (hij : i ≠ j) (hj : j ≠ 0) :
    Primrec (pOneWord n hij hj) := by
  by_cases hi : i = 0
  · let k := PrecisionTransvectionLists.third i j
    have hik := (third_ne_left hij).symm
    have hkj := third_ne_right hij
    have hk : k ≠ 0 := fun h0 => third_ne_left hij (h0.trans hi.symm)
    apply (wordComm_rec.comp (const [(localLetter (n + 1) hik hk 0, false)])
      (complementPolynomial_rec n hk hj hkj)).of_eq
    intro a
    rw [pOneWord, dite_eq_left hi, complementPolynomial_exact]
  · exact (complementPolynomial_rec n hi hj hij).of_eq fun a => by
      rw [pOneWord, dite_eq_right hi, complementPolynomial_exact]

section Programs

open PrecisionCircuitPrograms (Token program)

def leafVar (g : Generator) : Table I := fun i j =>
  if h : i ≠ j then [(var i j h g, false)] else []

def sumTables (l r : Table I) : Table I := fun i j => l i j ++ r i j

def subTables (l r : Table I) : Table I := fun i j => l i j ++ wordInverse (r i j)

def mulTables (l r : Table I) : Table I := fun i j =>
  let k := MatrixGroupWords.third i j
  wordComm (l i k) (r k j)

def mergeTables (f : Table I → Table I → Table I) (st : List (Table I)) : List (Table I) :=
  match st with
  | r :: l :: tl => f l r :: tl
  | _ => []

def stepWords (t : Token) : List (Table I) → List (Table I) :=
  ![(monoBase one :: ·), (leafVar var .x :: ·), (leafVar var .y :: ·), (leafVar var .z :: ·),
    mergeTables sumTables, mergeTables subTables, mergeTables mulTables] t

def exprTable (p : RelatorExpr Generator) : Table I := fun i j =>
  if h : i ≠ j then expressionWord one var p i j h else []

def wordsFrom (p : List Token) (i j : Fin 3) : Word I :=
  (((p.foldl (fun a t => stepWords one var t a) []).head?).getD (fun _ _ => [])) i j

-- Products only access the two off-diagonal components: the table diagonal is discarded.
omit [Primcodable I] in
theorem runWords_exact (p : RelatorExpr Generator) (st : List (Table I)) :
    ∃ T : Table I, (program p).foldl (fun a t => stepWords one var t a) st = T :: st ∧
      ∀ i j (h : i ≠ j), T i j = expressionWord one var p i j h := by
  induction p generalizing st with
  | one => exact ⟨monoBase one, rfl, fun i j h => by simp [monoBase, expressionWord, h]⟩
  | var g =>
    refine ⟨leafVar var g, ?_, fun i j h => by simp [leafVar, expressionWord, h]⟩
    cases g <;> rfl
  | add p q hp hq =>
    obtain ⟨L, hL, hL'⟩ := hp st
    obtain ⟨R, hR, hR'⟩ := hq (L :: st)
    refine ⟨sumTables L R, ?_, ?_⟩
    · rw [program, List.foldl_append, List.foldl_append, hL, hR]
      rfl
    · intro i j h
      rw [sumTables, expressionWord, hL' i j h, hR' i j h]
  | sub p q hp hq =>
    obtain ⟨L, hL, hL'⟩ := hp st
    obtain ⟨R, hR, hR'⟩ := hq (L :: st)
    refine ⟨subTables L R, ?_, ?_⟩
    · rw [program, List.foldl_append, List.foldl_append, hL, hR]
      rfl
    · intro i j h
      rw [subTables, expressionWord, hL' i j h, hR' i j h]
  | mul p q hp hq =>
    obtain ⟨L, hL, hL'⟩ := hp st
    obtain ⟨R, hR, hR'⟩ := hq (L :: st)
    refine ⟨mulTables L R, ?_, ?_⟩
    · rw [program, List.foldl_append, List.foldl_append, hL, hR]
      rfl
    · intro i j h
      rw [mulTables, expressionWord, hL' _ _ (ne_third_left i j),
        hR' _ _ (ne_third_right i j)]

omit [Primcodable I] in
theorem wordsFrom_exact (p : RelatorExpr Generator) (i j : Fin 3) (h : i ≠ j) :
    wordsFrom one var (program p) i j = expressionWord one var p i j h := by
  obtain ⟨T, hT, he⟩ := runWords_exact one var p []
  rw [wordsFrom, hT]
  exact he i j h

private theorem sumTables_rec : Primrec₂ (@sumTables I) :=
  table_rec fun i j => list_append.comp ((entry_rec i j).comp fst)
    ((entry_rec i j).comp snd)

private theorem subTables_rec : Primrec₂ (@subTables I) :=
  table_rec fun i j => list_append.comp ((entry_rec i j).comp fst)
    (wordInverse_rec.comp ((entry_rec i j).comp snd))

private theorem mulTables_rec : Primrec₂ (@mulTables I) :=
  table_rec fun i j => wordComm_rec.comp
    ((entry_rec i (MatrixGroupWords.third i j)).comp fst)
    ((entry_rec (MatrixGroupWords.third i j) j).comp snd)

private theorem mergeTables_rec (f : Table I → Table I → Table I) (hf : Primrec₂ f) :
    Primrec (mergeTables f) := by
  let defaultTable : Table I := fun _ _ => []
  let headTable := fun l : List (Table I) => l.head?.getD defaultTable
  have hhead : Primrec headTable := option_getD.comp list_head? (const _)
  have ht : Primrec fun l : List (Table I) =>
      f (headTable l.tail) (headTable l) :: l.tail.tail :=
    list_cons.comp (hf.comp (hhead.comp list_tail) hhead) (list_tail.comp list_tail)
  have hh : Primrec fun l : List (Table I) =>
      if 2 ≤ l.length then f (headTable l.tail) (headTable l) :: l.tail.tail else [] :=
    Primrec.ite (nat_le.comp (const 2) list_length) ht (const [])
  exact hh.of_eq fun l => by
    cases l with
    | nil => rfl
    | cons r st => cases st <;> rfl

theorem stepWords_rec : Primrec₂ (stepWords one var) := by
  apply fin_curry₁.mpr
  intro t
  fin_cases t
  · exact list_cons.comp (const _) .id
  · exact list_cons.comp (const _) .id
  · exact list_cons.comp (const _) .id
  · exact list_cons.comp (const _) .id
  · exact mergeTables_rec _ sumTables_rec
  · exact mergeTables_rec _ subTables_rec
  · exact mergeTables_rec _ mulTables_rec

theorem wordsFrom_rec (i j : Fin 3) : Primrec fun p => wordsFrom one var p i j :=
  (entry_rec i j).comp (option_getD.comp
    (list_head?.comp (list_foldl .id (const []) <|
      ((stepWords_rec one var).comp (snd.comp snd) (fst.comp snd)).to₂))
    (const (fun _ _ => [])))

def codedKill (n : ℕ) (p : List Token) : Word (Letter n) :=
  wordsFrom (fun i j h => topLetter n i j h 0)
    (fun i j h g => topLetter n i j h (variableIndex g)) p 0 1

theorem codedKill_exact (n : ℕ) (p : RelatorExpr Generator) :
    codedKill n (program p) = killWord n p := wordsFrom_exact _ _ p 0 1 (by decide)

theorem codedKill_rec (n : ℕ) : Primrec (codedKill n) := wordsFrom_rec _ _ 0 1

end Programs

end Papers.LowTotalDegree.BCSHalting.PrimitiveTransvectionWords
