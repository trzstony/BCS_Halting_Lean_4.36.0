module

public import Papers.LowTotalDegree.BCSHalting.HaltingFiniteCompleteness
import Mathlib.Tactic

/-! The passage from ordinary finitely presented group words to involutory
words, with a marked commutator. The forward witness uses two involutions
for each generator and adds a finite Boolean-flip register. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness

open Equiv Equiv.Perm HaltingInvolutions HaltingConjugacyWords HaltingLinearCompiler
open BaseGame BaseSlofstraCompiler QuantumParallelRepetition

variable {I K Q : Type}

/-- Boolean 'true' marks an inverse letter. -/
abbrev Word (I : Type) := List (I × Bool)

def value [Group Q] (f : I → Q) (w : Word I) : Q :=
  eval (fun ⟨i, b⟩ => if b then (f i)⁻¹ else f i) w

/-- Two letters per ordinary generator, with separate fresh letters a and j. -/
abbrev Letter (I : Type) := (I × Bool) ⊕ Bool

abbrev a (I : Type) : Letter I := .inr false
abbrev j (I : Type) : Letter I := .inr true

def expand (w : Word I) : List (Letter I) := w.flatMap fun ⟨i, inv⟩ =>
  if inv then [.inl (i, true), .inl (i, false)] else [.inl (i, false), .inl (i, true)]

def wordInverse (w : Word I) : Word I := w.reverse.map fun ⟨i, b⟩ => (i, !b)

private theorem eval_append [Group Q] (f : I → Q) (u v : List I) :
    eval f (u ++ v) = eval f u * eval f v := by
  simp [eval]

@[simp] theorem value_cons [Group Q] (f : I → Q) (i : I) (b : Bool) (w : Word I) :
    value f ((i, b) :: w) = (if b then (f i)⁻¹ else f i) * value f w := rfl

@[simp] theorem value_nil [Group Q] (f : I → Q) : value f [] = 1 := rfl

@[simp] theorem value_append [Group Q] (f : I → Q) (u v : Word I) :
    value f (u ++ v) = value f u * value f v := eval_append _ _ _

@[simp] theorem wordInverse_cons (i : I) (b : Bool) (w : Word I) :
    wordInverse ((i, b) :: w) = wordInverse w ++ [(i, !b)] := by
  simp only [wordInverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem expand_cons (i : I) (b : Bool) (w : Word I) :
    expand ((i, b) :: w) =
      (if b then [Sum.inl (i, true), Sum.inl (i, false)]
        else [Sum.inl (i, false), Sum.inl (i, true)]) ++ expand w := rfl

theorem value_wordInverse [Group Q] (f : I → Q) (w : Word I) :
    value f (wordInverse w) = (value f w)⁻¹ := by
  induction w with
  | nil => simp [wordInverse, value]
  | cons h w ih =>
    obtain ⟨i, b⟩ := h
    cases b <;> simp [ih]

/-- First replace the original relators, then adjoin the one equation
(W a W^{-1}a j=1). Both a and j are already involutions. -/
def markedRelators (R : K → Word I) (W : Word I) : K ⊕ Unit → List (Letter I)
  | .inl k => expand (R k)
  | .inr _ => expand W ++ [a I] ++ expand (wordInverse W) ++ [a I, j I]

theorem eval_expand [Group Q] (v : Letter I → Q) (f : I → Q)
    (hSquare : ∀ i, v i * v i = 1)
    (hSplit : ∀ i, v (.inl (i, false)) * v (.inl (i, true)) = f i)
    (w : Word I) :
    eval v (expand w) = value f w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    obtain ⟨i, b⟩ := u
    have hInv : v (.inl (i, true)) * v (.inl (i, false)) = (f i)⁻¹ := by
      rw [← hSplit, mul_inv_rev, inv_eq_of_mul_eq_one_right (hSquare _),
        inv_eq_of_mul_eq_one_right (hSquare _)]
    cases b
    · simp only [expand_cons, Bool.false_eq_true, ↓reduceIte, eval_append, eval_cons, eval_nil,
        mul_one, hSplit, ih, value_cons]
    · simp only [expand_cons, ↓reduceIte, eval_append, eval_cons, eval_nil,
        mul_one, hInv, ih, value_cons]

section Witness

variable [Group Q] [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
def markerHom : Q →* Perm (Bool × Q) where
  toFun := markerTranslate
  map_one' := by
    apply Equiv.ext
    intro x
    change (x.1, 1 * x.2) = x
    rw [one_mul]
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change (x.1, (g * h) * x.2) = (x.1, g * (h * x.2))
    rw [mul_assoc]

omit [Fintype Q] [DecidableEq Q] in
theorem value_markerHom (f : I → Q) (w : Word I) :
    value (fun i => markerHom (f i)) w = markerHom (value f w) := by
  induction w with
  | nil => simp [value]
  | cons h w ih =>
    obtain ⟨i, b⟩ := h
    cases b <;> simp [ih]

omit [Fintype Q] [DecidableEq Q] in
/-- An ordinary finite witness yields an involutory finite witness for the
explicit word compiler, with the distinguished commutator surviving. -/
theorem finiteWitness_of_group (R : K → Word I) (W : Word I) (f : I → Q)
    (hR : ∀ k, value f (R k) = 1) (hW : value f W ≠ 1) :
    ∃ v : Letter I → Perm (Bool × Q), (∀ i, v i * v i = 1) ∧
      (∀ k, eval v (markedRelators R W k) = 1) ∧ v (j I) ≠ 1 := by
  classical
  let J := markerTranslate (value f W) * flipAt 1 * (markerTranslate (value f W))⁻¹ *
    (flipAt 1)⁻¹
  have hJ : J * J = 1 ∧ J ≠ 1 := marked_commutator (value f W) hW
  have hsplit (i : I) : ∃ u v : Perm (Bool × Q),
      u * u = 1 ∧ v * v = 1 ∧ u * v = markerHom (f i) := two_involutions _
  choose u v hu hv huv using hsplit
  let V : Letter I → Perm (Bool × Q)
    | .inl (i, false) => u i
    | .inl (i, true) => v i
    | .inr false => flipAt 1
    | .inr true => J
  have hSquare (i : Letter I) : V i * V i = 1 := by
    rcases i with ⟨i, b⟩ | b
    · cases b
      · exact hu i
      · exact hv i
    · cases b
      · exact flipAt_square 1
      · exact hJ.1
  have hf (w : Word I) : eval V (expand w) = markerHom (value f w) :=
    (eval_expand V (fun i => markerHom (f i)) hSquare huv w).trans (value_markerHom f w)
  refine ⟨V, hSquare, ?_, hJ.2⟩
  rintro (k | _)
  · change eval V (expand (R k)) = 1
    rw [hf, hR, map_one]
  · change eval V (expand W ++ [a I] ++ expand (wordInverse W) ++ [a I, j I]) = 1
    simp only [eval_append, hf, value_wordInverse, map_inv, eval_cons, eval_nil, mul_one]
    change markerTranslate (value f W) * flipAt 1 *
      ((markerTranslate (value f W))⁻¹ * (flipAt 1 * J)) = 1
    have hA : (flipAt (1 : Q))⁻¹ = flipAt 1 := inv_eq_of_mul_eq_one_right (flipAt_square 1)
    have hJJ : J = markerTranslate (value f W) * flipAt 1 *
        (markerTranslate (value f W))⁻¹ * flipAt 1 := by
      unfold J
      rw [hA]
    rw [← mul_assoc, ← mul_assoc, ← hJJ, hJ.1]

instance markedConjDecidableEq [DecidableEq I] [DecidableEq K] (R : K → Word I) (W : Word I) :
    DecidableEq (ConjIdx (markedRelators R W)) := by
  let _ : DecidableEq (Letter I) := inferInstance
  let _ : DecidableEq (Σ r : K ⊕ Unit, Bool × Fin ((markedRelators R W r).length)) :=
    inferInstance
  exact instDecidableEqSum

set_option maxSynthPendingDepth 16 in
omit [Fintype Q] [DecidableEq Q] in
/-- From a finite model of the original group presentation in which the
marked word survives, the fully compiled base game has an attained score of 1. -/
theorem groupWitness_exists_perfect [Finite Q] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (R : K → Word I) (W : Word I) (f : I → Q)
    (hR : ∀ k, value f (R k) = 1) (hW : value f W ≠ 1) :
    ∃ T : Strategy
      (game (compile (rowLayout (markedRelators R W) (j I))
        (conjugacy (markedRelators R W) (j I)))),
      T.winProbability = 1 := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨v, hInv, hRel, hj⟩ := finiteWitness_of_group R W f hR hW
  exact finiteWitness_exists_perfect (markedRelators R W) v hInv hRel (j I) hj

end Witness

end Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
