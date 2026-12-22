import NativeGridResidual
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A literal complex-matrix arithmetic residual for a fixed-dimension
two-player game. It uses Gram factors, so all positivity constraints are
exact by construction. -/
set_option autoImplicit false
namespace HaltingLCS.NativeGridFeasibility

open scoped BigOperators
open scoped ComplexOrder MatrixOrder Kronecker
abbrev CExpr (d : ℕ) := Expr d × Expr d

namespace CExpr
variable {d : ℕ}
def zero : CExpr d := (.const 0, .const 0)
def one : CExpr d := (.const 1, .const 0)
def add (a b : CExpr d) : CExpr d := (.add a.1 b.1, .add a.2 b.2)
def neg (a : CExpr d) : CExpr d := (.neg a.1,.neg a.2)
def sub (a b : CExpr d) : CExpr d := add a (neg b)
def mul (a b : CExpr d) : CExpr d :=
  (.add (.mul a.1 b.1) (.neg (.mul a.2 b.2)), .add (.mul a.1 b.2) (.mul a.2 b.1))
def conj (a : CExpr d) : CExpr d := (a.1,.neg a.2)
def varPair (i j : Fin d) : CExpr d :=
  (.add (.mul (.const 2) (.var i)) (.const (-1)),
    .add (.mul (.const 2) (.var j)) (.const (-1)))
def sum {α : Type*} (s : List α) (f : α → CExpr d) : CExpr d :=
  s.foldr (fun a acc => add (f a) acc) zero
def error (a : CExpr d) : Expr d := .add (.abs a.1) (.abs a.2)

noncomputable def eval (a : CExpr d) (x : Fin d → ℝ) : ℂ :=
  ⟨a.1.real x, a.2.real x⟩

@[simp] theorem eval_zero (x : Fin d → ℝ) : eval zero x = 0 := rfl
@[simp] theorem eval_one (x : Fin d → ℝ) : eval one x = 1 := rfl
@[simp] theorem eval_add (a b : CExpr d) (x : Fin d → ℝ) :
    eval (add a b) x = eval a x + eval b x := rfl
@[simp] theorem eval_neg (a : CExpr d) (x : Fin d → ℝ) :
    eval (neg a) x = -eval a x := rfl
@[simp] theorem eval_sub (a b : CExpr d) (x : Fin d → ℝ) :
    eval (sub a b) x = eval a x - eval b x := by
  simp [sub, sub_eq_add_neg]
@[simp] theorem eval_conj (a : CExpr d) (x : Fin d → ℝ) :
    eval (conj a) x = star (eval a x) := rfl
@[simp] theorem eval_mul (a b : CExpr d) (x : Fin d → ℝ) :
    eval (mul a b) x = eval a x * eval b x := by
  apply Complex.ext <;> simp [eval,mul,Expr.real,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
@[simp] theorem eval_varPair (i j : Fin d) (x : Fin d → ℝ) :
    eval (varPair i j) x = ⟨2*x i - 1, 2*x j - 1⟩ := by
  apply Complex.ext <;> simp [eval,varPair,Expr.real,sub_eq_add_neg]
@[simp] theorem eval_sum {α : Type*} (s : List α) (f : α → CExpr d)
    (x : Fin d → ℝ) : eval (sum s f) x = (s.map fun i => eval (f i) x).sum := by
  induction s with
  | nil => simp [sum]
  | cons i s ih =>
    change eval (add (f i) (sum s f)) x = _
    simp [ih]

theorem error_nonneg (a : CExpr d) (x : Fin d → ℝ) :
    0 ≤ (error a).real x := by
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem error_eq_zero_iff (a : CExpr d) (x : Fin d → ℝ) :
    (error a).real x = 0 ↔ eval a x = 0 := by
  change |a.1.real x| + |a.2.real x| = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)]
  simp [eval, Complex.ext_iff]

end CExpr
/-! Matrix-expression operations use explicit finite lists with no
repetition. The implementation can supply List.finRange and product
enumerations, so this lemma never requires deciding a real predicate. -/
namespace MatrixExpr

variable {d : ℕ} {ι κ τ : Type*}

abbrev Mat (d : ℕ) (ι κ : Type*) := ι → κ → CExpr d

noncomputable def eval (M : Mat d ι κ) (x : Fin d → ℝ) : Matrix ι κ ℂ :=
  fun i j => (M i j).eval x

def multiply (s : List κ) (M : Mat d ι κ) (N : Mat d κ τ) : Mat d ι τ :=
  fun i j => CExpr.sum s (fun k => CExpr.mul (M i k) (N k j))

def adjoint (M : Mat d ι κ) : Mat d κ ι := fun i j => CExpr.conj (M j i)

def gram (s : List ι) (K : Mat d ι κ) : Mat d κ κ :=
  multiply s (adjoint K) K

def trace (s : List ι) (M : Mat d ι ι) : CExpr d :=
  CExpr.sum s (fun i => M i i)

def kron {ι' κ' : Type*} (M : Mat d ι κ) (N : Mat d ι' κ') :
    Mat d (ι × ι') (κ × κ') := fun i j => CExpr.mul (M i.1 j.1) (N i.2 j.2)

@[simp] theorem eval_adjoint (M : Mat d ι κ) (x : Fin d → ℝ) :
    eval (adjoint M) x = Matrix.conjTranspose (eval M x) := by
  ext i j
  simp [eval, adjoint, Matrix.conjTranspose_apply]

theorem sum_list_eq_fintype [Fintype κ] [DecidableEq κ] (s : List κ)
    (hs : s.Nodup) (hall : ∀ i, i ∈ s) (f : κ → ℂ) :
    (s.map f).sum = ∑ i, f i := by
  have he : s.toFinset = Finset.univ := by
    ext i
    simp [hall]
  rw [← he, List.sum_toFinset _ hs]

@[simp] theorem eval_multiply [Fintype κ] [DecidableEq κ] (s : List κ)
    (hs : s.Nodup) (hall : ∀ i, i ∈ s) (M : Mat d ι κ) (N : Mat d κ τ)
    (x : Fin d → ℝ) : eval (multiply s M N) x = eval M x * eval N x := by
  ext i j
  simpa only [eval, multiply, CExpr.eval_sum, CExpr.eval_mul, Matrix.mul_apply] using
    sum_list_eq_fintype s hs hall (fun k => (M i k).eval x * (N k j).eval x)

theorem eval_gram [Fintype ι] [DecidableEq ι] (s : List ι)
    (hs : s.Nodup) (hall : ∀ i, i ∈ s) (K : Mat d ι κ) (x : Fin d → ℝ) :
    eval (gram s K) x = Matrix.conjTranspose (eval K x) * eval K x := by
  rw [gram, eval_multiply s hs hall, eval_adjoint]

theorem eval_trace [Fintype ι] [DecidableEq ι] (s : List ι)
    (hs : s.Nodup) (hall : ∀ i, i ∈ s) (M : Mat d ι ι) (x : Fin d → ℝ) :
    (trace s M).eval x = Matrix.trace (eval M x) := by
  simp only [trace, CExpr.eval_sum, Matrix.trace]
  exact sum_list_eq_fintype s hs hall _

theorem eval_kron {ι' κ' : Type*} (M : Mat d ι κ) (N : Mat d ι' κ')
    (x : Fin d → ℝ) : eval (kron M N) x = (eval M x) ⊗ₖ (eval N x) := by
  ext i j
  simp [eval,kron,Matrix.kroneckerMap_apply]

end MatrixExpr
end HaltingLCS.NativeGridFeasibility
#print axioms HaltingLCS.NativeGridFeasibility.MatrixExpr.eval_gram
#print axioms HaltingLCS.NativeGridFeasibility.MatrixExpr.eval_trace
#print axioms HaltingLCS.NativeGridFeasibility.MatrixExpr.eval_kron
