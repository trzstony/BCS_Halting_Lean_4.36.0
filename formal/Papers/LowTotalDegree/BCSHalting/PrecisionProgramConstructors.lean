module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCircuitPrograms
import Mathlib.Tactic

/-! Postfix constructors and the exact syntactic substitution used by the
four-relator compiler. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionProgramConstructors

open Primrec PrecisionCircuitPrograms FourRelatorCompiler

abbrev Code := List Token

def one : Code := [0]
def x : Code := [1]
def y : Code := [2]
def z : Code := [3]
def add (a b : Code) : Code := a ++ b ++ [4]
def sub (a b : Code) : Code := a ++ b ++ [5]
def mul (a b : Code) : Code := a ++ b ++ [6]
def zero : Code := sub one one

def pow (a : Code) : ℕ → Code
  | 0 => one
  | n + 1 => mul (pow a n) a

def sum (base : Code) (l : List Code) : Code := l.foldr add base

def emit {G : Type} (u : Code) (v : G → Code) : RelatorExpr G → Code
  | .one => u
  | .var g => v g
  | .add p q => add (emit u v p) (emit u v q)
  | .sub p q => sub (emit u v p) (emit u v q)
  | .mul p q => mul (emit u v p) (emit u v q)

@[simp] theorem emit_one {G : Type} (u : Code) (v : G → Code) :
    emit u v 1 = u := rfl
@[simp] theorem emit_zero {G : Type} (u : Code) (v : G → Code) :
    emit u v 0 = sub u u := rfl
@[simp] theorem emit_add {G : Type} (u : Code) (v : G → Code) (p q : RelatorExpr G) :
    emit u v (p + q) = add (emit u v p) (emit u v q) := rfl
@[simp] theorem emit_sub {G : Type} (u : Code) (v : G → Code) (p q : RelatorExpr G) :
    emit u v (p - q) = sub (emit u v p) (emit u v q) := rfl
@[simp] theorem emit_mul {G : Type} (u : Code) (v : G → Code) (p q : RelatorExpr G) :
    emit u v (p * q) = mul (emit u v p) (emit u v q) := rfl

@[simp] theorem program_one : program 1 = one := rfl
@[simp] theorem program_zero : program 0 = zero := rfl
@[simp] theorem program_add (p q : RelatorExpr Generator) :
    program (p + q) = add (program p) (program q) := rfl
@[simp] theorem program_sub (p q : RelatorExpr Generator) :
    program (p - q) = sub (program p) (program q) := rfl
@[simp] theorem program_mul (p q : RelatorExpr Generator) :
    program (p * q) = mul (program p) (program q) := rfl

theorem program_subst {G : Type} (u : RelatorExpr Generator) (v : G → RelatorExpr Generator)
    (p : RelatorExpr G) :
    program (substExpr u v p) = emit (program u) (fun g => program (v g)) p := by
  induction p <;> first | rfl | simp_all [substExpr, emit, add, sub, mul]
 
theorem emit_sum {G : Type} (u : Code) (v : G → Code) (l : List (RelatorExpr G)) :
    emit u v (RelatorExpr.sum l) = sum (sub u u) (l.map (emit u v)) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [RelatorExpr.sum, emit, sum, List.map_cons,
      List.foldr_cons, ih]

theorem program_sum (l : List (RelatorExpr Generator)) :
    program (RelatorExpr.sum l) = sum zero (l.map program) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [RelatorExpr.sum, program_add, sum, List.map_cons, List.foldr_cons, ih]

theorem program_pow (a : RelatorExpr Generator) (n : ℕ) :
    program (powExpr a n) = pow (program a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powExpr, program_mul, ih, pow]

def pivotCode : Code := sub one (mul y x)
def witnessCode : Code := mul (mul pivotCode z) pivotCode
def unitCode (i j : ℕ) : Code := mul (mul (pow y i) pivotCode) (pow x j)

theorem program_pivot : program pivot = pivotCode := rfl
theorem program_witness : program witness = witnessCode := rfl

theorem program_unit (i j : ℕ) : program (unitExpr i j) = unitCode i j := by
  unfold unitExpr unitCode
  rw [program_mul, program_mul, program_pow, program_pow, program_pivot]
  rfl

theorem add_rec : Primrec₂ add :=
  list_append.comp₂ (list_append.comp fst snd).to₂ (Primrec₂.const [4])

theorem sub_rec : Primrec₂ sub :=
  list_append.comp₂ (list_append.comp fst snd).to₂ (Primrec₂.const [5])

theorem mul_rec : Primrec₂ mul :=
  list_append.comp₂ (list_append.comp fst snd).to₂ (Primrec₂.const [6])

theorem pow_rec : Primrec₂ pow := by
  have h : Primrec₂ fun (a : Code) (z : ℕ × Code) => mul z.2 a :=
    (mul_rec.comp (snd.comp snd) fst).to₂
  exact (nat_rec (const one) h).of_eq fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (mul · a) ih

theorem sum_rec : Primrec₂ sum :=
  list_foldr snd fst ((add_rec.comp (fst.comp snd) (snd.comp snd)).to₂)

theorem unitCode_rec : Primrec₂ unitCode :=
  mul_rec.comp₂ ((mul_rec.comp (pow_rec.comp (const y) fst) (const pivotCode)).to₂)
    ((pow_rec.comp (const x) snd).to₂)

end Papers.LowTotalDegree.BCSHalting.PrecisionProgramConstructors
