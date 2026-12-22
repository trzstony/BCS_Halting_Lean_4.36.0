module

public import Papers.LowTotalDegree.BCSHalting.TilingWitness
public import Mathlib.Algebra.FreeAlgebra
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

/-- Generator names in the finite presentation; the Boolean is the inverse flag. -/
inductive TilingGenerator (n : ℕ) where
  | e | v | s (j : Fin 2) (inv : Bool) | t (j : Fin 2) (inv : Bool)
  | u (i : Fin n) | q (i : Fin n)
  deriving DecidableEq, Repr

/-- Executable syntax for polynomials with integer coefficients, interpreted
in characteristic two for the finite algebra witness. -/
inductive RelatorExpr (G : Type) where
  | one | var (x : G) | add (a b : RelatorExpr G)
  | sub (a b : RelatorExpr G) | mul (a b : RelatorExpr G)
  deriving Repr

namespace RelatorExpr

instance {G} : One (RelatorExpr G) := ⟨.one⟩
instance {G} : Zero (RelatorExpr G) := ⟨.sub .one .one⟩
instance {G} : Add (RelatorExpr G) := ⟨.add⟩
instance {G} : Sub (RelatorExpr G) := ⟨.sub⟩
instance {G} : Mul (RelatorExpr G) := ⟨.mul⟩

def eval {G R} [Ring R] (f : G → R) : RelatorExpr G → R
  | .one => 1
  | .var x => f x
  | .add a b => eval f a + eval f b
  | .sub a b => eval f a - eval f b
  | .mul a b => eval f a * eval f b

@[simp] theorem eval_one {G R} [Ring R] (f : G → R) : eval f 1 = 1 := rfl
@[simp] theorem eval_zero {G R} [Ring R] (f : G → R) : eval f 0 = 0 := sub_self 1
@[simp] theorem eval_add {G R} [Ring R] (f : G → R) (a b : RelatorExpr G) :
    eval f (a+b) = eval f a + eval f b := rfl
@[simp] theorem eval_sub {G R} [Ring R] (f : G → R) (a b : RelatorExpr G) :
    eval f (a-b) = eval f a - eval f b := rfl
@[simp] theorem eval_mul {G R} [Ring R] (f : G → R) (a b : RelatorExpr G) :
    eval f (a*b) = eval f a * eval f b := rfl

def sum {G} : List (RelatorExpr G) → RelatorExpr G
  | [] => 0
  | a :: as => a + sum as

@[simp] theorem eval_sum {G R} [Ring R] (f : G → R) (l : List (RelatorExpr G)) :
    eval f (sum l) = (l.map (eval f)).sum := by
  induction l with
  | nil => simp [sum]
  | cons _ _ ih => simp [sum, ih]

noncomputable def polynomial {G} (p : RelatorExpr G) : FreeAlgebra (ZMod 2) G :=
  eval (FreeAlgebra.ι (ZMod 2)) p

@[simp] theorem lift_polynomial {G R} [Ring R] [Algebra (ZMod 2) R]
    (f : G → R) (p : RelatorExpr G) :
    FreeAlgebra.lift (ZMod 2) f p.polynomial = eval f p := by
  induction p <;> simp_all [polynomial, eval]

end RelatorExpr

open RelatorExpr in
/-- The finite list of relators from manuscript Step 1, produced from tile data. -/
def tilingRelators (T : Wang.TileSet) : List (RelatorExpr (TilingGenerator T.length)) :=
  let e := var .e
  let v := var .v
  let b := 1 - e
  let s := fun j k => var (.s j k : TilingGenerator T.length)
  let t := fun j k => var (.t j k : TilingGenerator T.length)
  let u := fun i => var (.u i : TilingGenerator T.length)
  let q := fun i => var (.q i : TilingGenerator T.length)
  let jx := List.finRange 2
  let ix := List.finRange T.length
  let ax := [false, true]
  let conj := fun j a => t j false * a * t j true
  let comm := fun a c : RelatorExpr (TilingGenerator T.length) => a*c - c*a
  [e*e-e, b*v*e-v, comm (s 0 false) (s 1 false), comm (t 0 false) (t 1 false),
    sum (ix.map q) - 1] ++
  (jx.flatMap fun j =>
    [s j true*s j false-b, s j false*s j true-b, t j true*t j false-1,
      t j false*t j true-1, conj j e-e, conj j v-s j false*v] ++
    (ax.map fun a => b*s j a*b-s j a) ++
    (jx.flatMap fun k => ax.map fun a => conj j (s k a)-s k a) ++
    (ix.map fun i => conj j (u i)-u i)) ++
  (ix.flatMap fun i =>
    [e*u i*b-u i, comm (q i) e, comm (q i) v, e*q i-u i*v] ++
    (jx.flatMap fun j => ax.map fun a => comm (q i) (s j a)) ++
    (ix.flatMap fun k =>
      [q i*q k-(if i = k then q i else 0), comm (q i) (u k)] ++
      (if Wang.WangTile.HMatches (T.get i) (T.get k) then []
        else [e*q i*(e*conj 0 (q k))]) ++
      (if Wang.WangTile.VMatches (T.get i) (T.get k) then []
        else [e*q i*(e*conj 1 (q k))])))

end Papers.LowTotalDegree.BCSHalting
