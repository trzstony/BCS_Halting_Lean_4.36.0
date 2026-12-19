module

public import Papers.LowTotalDegree.BCSHalting.FiniteMatrixSpecialization
public import Papers.LowTotalDegree.BCSHalting.HaltingGroupWitness
public import Papers.LowTotalDegree.BCSHalting.FourRelatorCompiler
import Mathlib.Tactic

/-! A direct word compiler for ring expressions over three coordinates.
Multiplication is the elementary group commutator, with a computably chosen
third coordinate. The resulting words need no search in a presented group. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixGroupWords

open FiniteMatrixSpecialization HaltingGroupWitness FourRelatorCompiler RelatorExpr

variable {ι A I : Type} [Fintype ι] [DecidableEq ι] [Ring A]

theorem transvection_neg {i j : ι} (h : i ≠ j) (a : A) :
    transvectionUnit i j h (-a) = (transvectionUnit i j h a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [transvectionUnit_mul, add_neg_cancel, transvectionUnit_zero]

/-- Elementary commutator over an arbitrary, possibly noncommutative ring. -/
theorem transvection_comm {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : A) :
    transvectionUnit i j hij a * transvectionUnit j k hjk b *
      (transvectionUnit i j hij a)⁻¹ * (transvectionUnit j k hjk b)⁻¹ =
        transvectionUnit i k hik (a * b) := by
  have hm : transvectionUnit i j hij a * transvectionUnit j k hjk b =
      transvectionUnit i k hik (a * b) *
        (transvectionUnit j k hjk b * transvectionUnit i j hij a) := by
    apply Units.ext
    change (1 + Matrix.single i j a) * (1 + Matrix.single j k b) =
      (1 + Matrix.single i k (a * b)) * ((1 + Matrix.single j k b) * (1 + Matrix.single i j a))
    have h₁ : Matrix.single i k (a * b) * Matrix.single j k b = 0 :=
      Matrix.single_mul_single_of_ne (a * b) i k j hjk.symm b
    have h₂ : Matrix.single i k (a * b) * Matrix.single i j a = 0 :=
      Matrix.single_mul_single_of_ne (a * b) i k i hik.symm a
    have h₃ : Matrix.single j k b * Matrix.single i j a = 0 :=
      Matrix.single_mul_single_of_ne b j k i hik.symm a
    simp only [Matrix.mul_add, Matrix.add_mul, one_mul, mul_one,
      Matrix.single_mul_single_same, h₁, h₂, h₃, add_zero]
    abel
  rw [hm]
  simp [mul_assoc]

@[simp] theorem value_letter {Q : Type} [Group Q] (f : I → Q) (i : I) :
    value f [(i, false)] = f i := by simp

def wordComm (u v : Word I) : Word I := u ++ v ++ wordInverse u ++ wordInverse v

theorem value_wordComm {Q : Type} [Group Q] (f : I → Q) (u v : Word I) :
    value f (wordComm u v) = value f u * value f v * (value f u)⁻¹ * (value f v)⁻¹ := by
  simp [wordComm, value_wordInverse, mul_assoc]

def third (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

theorem ne_third_left (i j : Fin 3) : i ≠ third i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem ne_third_right (i j : Fin 3) : third i j ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

variable {Γ : Type}

/-- Compile the expression as an elementary entry of a three-coordinate block. -/
def expressionWord (one : (i j : Fin 3) → i ≠ j → I)
    (var : (i j : Fin 3) → i ≠ j → Γ → I) (p : RelatorExpr Γ)
    (i j : Fin 3) (h : i ≠ j) : Word I :=
  match p with
  | .one => [(one i j h, false)]
  | .var g => [(var i j h g, false)]
  | .add a b => expressionWord one var a i j h ++ expressionWord one var b i j h
  | .sub a b => expressionWord one var a i j h ++ wordInverse (expressionWord one var b i j h)
  | .mul a b => wordComm
      (expressionWord one var a i (third i j) (ne_third_left i j))
      (expressionWord one var b (third i j) j (ne_third_right i j))

theorem value_expressionWord (e : Fin 3 ↪ ι) (f : I → (Matrix ι ι A)ˣ)
    (v : Γ → A) (one : (i j : Fin 3) → i ≠ j → I)
    (var : (i j : Fin 3) → i ≠ j → Γ → I)
    (hOne : ∀ i j h, f (one i j h) = transvectionUnit (e i) (e j) (e.injective.ne h) 1)
    (hVar : ∀ i j h g, f (var i j h g) = transvectionUnit (e i) (e j) (e.injective.ne h) (v g))
    (p : RelatorExpr Γ) (i j : Fin 3) (h : i ≠ j) :
    value f (expressionWord one var p i j h) =
      transvectionUnit (e i) (e j) (e.injective.ne h) (eval v p) := by
  induction p generalizing i j with
  | one => simpa [expressionWord, eval] using hOne i j h
  | var g => simpa [expressionWord, eval] using hVar i j h g
  | add a b ha hb => simp [expressionWord, eval, ha, hb, transvectionUnit_mul]
  | sub a b ha hb =>
    simp only [expressionWord, eval, value_append, ha, hb, value_wordInverse, sub_eq_add_neg]
    rw [← transvection_neg (e.injective.ne h), transvectionUnit_mul]
  | mul a b ha hb =>
    simp only [expressionWord, eval, value_wordComm, ha, hb]
    exact transvection_comm (e.injective.ne (ne_third_left i j))
      (e.injective.ne (ne_third_right i j)) (e.injective.ne h) _ _

end Papers.LowTotalDegree.BCSHalting.MatrixGroupWords
