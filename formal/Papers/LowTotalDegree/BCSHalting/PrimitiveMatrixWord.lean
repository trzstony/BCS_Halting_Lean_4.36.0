module

public import Papers.LowTotalDegree.BCSHalting.PrimitiveFreePolynomial
public import Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSSearch
import Mathlib.Tactic

/-! Primitive recursion for the checked word problem in any fixed finite
letter alphabet of the actual matrix group. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrimitiveMatrixWord

open Primrec ExecutableMatrixWord PrimitiveFreePolynomial
open FourRelatorCompiler (Generator)
open HaltingGroupWitness (Word wordInverse)
open MatrixRationalSOSSearch (relabel eqWord)

def generatorCode : Generator ≃ Fin 3 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
  invFun := ![.x, .y, .z]
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Generator := Primcodable.ofEquiv (Fin 3) generatorCode

private theorem matrix_entry {m : ℕ} (i j : Fin m) : Primrec fun a : Mat m => a i j :=
  fin_app.comp (fin_app.comp .id (const i)) (const j)

private theorem matrix_rec {m : ℕ} {A : Type} [Primcodable A] {f : A → Mat m}
    (hf : ∀ i j, Primrec fun a => f a i j) : Primrec f := by
  have h₁ (i : Fin m) : Primrec (fun a => f a i) :=
    fin_curry.mpr <| ((fin_curry₁ (f := fun j a => f a i j)).mpr (hf i)).swap
  exact fin_curry.mpr <| ((fin_curry₁ (f := fun i a => f a i)).mpr h₁).swap

theorem multiply_rec {m : ℕ} : Primrec₂ (multiplyCode (m := m)) := by
  apply matrix_rec
  intro i j
  refine list_flatMap (const (List.finRange m)) (Primrec₂.swap ?_)
  refine fin_curry₁.mpr (fun l => ?_)
  exact product_rec.comp ((matrix_entry i l).comp fst) ((matrix_entry l j).comp snd)

private def matrixOf {I : Type} (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (w : Word I) : Mat (n + 8) :=
  w.foldr (fun a M => multiplyCode (letterCode n (label a.1)) M) (identityCode (n + 8))

private theorem matrixOf_eq {I : Type} (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (w : Word I) : matrixOf n label w = wordCode n (relabel label w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    change multiplyCode (letterCode n (label i)) (matrixOf n label w) =
      multiplyCode (letterCode n (label i)) (wordCode n (relabel label w))
    rw [ih]

private theorem matrixOf_rec {I : Type} [Primcodable I] [Finite I] (n : ℕ)
    (label : I → MatrixMachineWitness.Letter n) : Primrec (matrixOf n label) :=
  list_foldr .id (const (identityCode (n + 8))) <| to₂ <|
    multiply_rec.comp
      ((dom_finite fun a : I × Bool => letterCode n (label a.1)).comp (fst.comp snd))
      (snd.comp snd)

private theorem finAll_rec {A : Type} [Primcodable A] {m : ℕ} {f : A → Fin m → Bool}
    (hf : ∀ i, Primrec fun a => f a i) : Primrec fun a => decide (∀ i, f a i = true) := by
  refine (list_all (list_ofFn hf) Primrec₂.right).of_eq fun a => ?_
  exact Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])

theorem trueWord_relabel_rec {I : Type} [Primcodable I] [Finite I] (n : ℕ)
    (label : I → MatrixMachineWitness.Letter n) :
    Primrec (fun w => trueWord n (relabel label w)) := by
  have h₀ : Primrec fun w => decide (∀ i j : Fin (n + 8),
      ExecutableFreePolynomial.same (matrixOf n label w i j)
        (identityCode (n + 8) i j) = true) := by
    apply (finAll_rec fun i => finAll_rec fun j =>
      same_rec.comp ((matrix_entry i j).comp (matrixOf_rec n label))
        (const (identityCode (n + 8) i j))).of_eq
    intro w
    simp
  exact h₀.of_eq (fun w => by simp [matrixOf_eq, trueWord])

theorem wordInverse_rec {I : Type} [Primcodable I] : Primrec (wordInverse (I := I)) :=
  list_map list_reverse ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd)))

theorem eqWord_rec {I : Type} [Primcodable I] [Finite I] (n : ℕ)
    (label : I → MatrixMachineWitness.Letter n) : Primrec₂ (eqWord n label) :=
  (trueWord_relabel_rec n label).comp (list_append.comp fst (wordInverse_rec.comp snd))

end Papers.LowTotalDegree.BCSHalting.PrimitiveMatrixWord
