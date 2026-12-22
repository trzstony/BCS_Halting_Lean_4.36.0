import NativeGridProgram

set_option autoImplicit false

namespace HaltingLCS.NativeGridFeasibility
open Papers.LowTotalDegree.BCSHalting PrimitiveGaussianCodes
open Primrec

def atom (q : RatCode) : Program := [(0,q)]
def coord (i : ℕ) : Program := [(1,(i,0,0))]
def unary (tag : ℕ) (a : Program) : Program := a ++ [(tag,zeroCode)]
def binary (tag : ℕ) (a b : Program) : Program := a ++ b ++ [(tag,zeroCode)]

theorem atom_rec : Primrec atom :=
  list_cons.comp ((const 0).pair Primrec.id) (const [])

theorem coord_rec : Primrec coord :=
  list_cons.comp ((const 1).pair (Primrec.id.pair (const (0,0)))) (const [])

theorem unary_rec : Primrec₂ unary :=
  (list_append.comp snd (list_cons.comp (fst.pair (const zeroCode)) (const []))).to₂

theorem binary_rec (tag : ℕ) : Primrec₂ (binary tag) :=
  (list_append.comp (list_append.comp fst snd) (const [(tag,zeroCode)])).to₂

def sumPrograms (l : List Program) : Program := l.foldl (binary 2) (atom zeroCode)
def prodPrograms (l : List Program) : Program := l.foldl (binary 4) (atom oneCode)
def maxPrograms (l : List Program) : Program := l.foldl (binary 6) (atom zeroCode)

theorem sumPrograms_rec : Primrec sumPrograms :=
  list_foldl Primrec.id (const _) ((binary_rec 2).comp (fst.comp snd) (snd.comp snd)).to₂

theorem prodPrograms_rec : Primrec prodPrograms :=
  list_foldl Primrec.id (const _) ((binary_rec 4).comp (fst.comp snd) (snd.comp snd)).to₂

theorem maxPrograms_rec : Primrec maxPrograms :=
  list_foldl Primrec.id (const _) ((binary_rec 6).comp (fst.comp snd) (snd.comp snd)).to₂

theorem Expr.compile_foldl_add {d : ℕ} (l : List (Expr d)) (z : Expr d) :
    (l.foldl Expr.add z).compile = (l.map Expr.compile).foldl (binary 2) z.compile := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, ih]
    rfl

theorem Expr.compile_foldl_mul {d : ℕ} (l : List (Expr d)) (z : Expr d) :
    (l.foldl Expr.mul z).compile = (l.map Expr.compile).foldl (binary 4) z.compile := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, ih]
    rfl

theorem Expr.compile_foldl_max {d : ℕ} (l : List (Expr d)) (z : Expr d) :
    (l.foldl Expr.max z).compile = (l.map Expr.compile).foldl (binary 6) z.compile := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, ih]
    rfl

end HaltingLCS.NativeGridFeasibility
