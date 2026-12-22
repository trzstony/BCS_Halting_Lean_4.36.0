module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineCodeOrder
public import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Numeric constructors for the actual dependent base alphabet. Variable
bounds are not part of the code: the Fin and sigma instances store the
index and its payload. This keeps the same names as the existing layout. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes

open Primrec HaltingLinearCompiler BaseSlofstraCompiler MatrixMachineCodeOrder
open Encodable

def left (n : ℕ) := 2 * n
def right (n : ℕ) := 2 * n + 1

@[simp] theorem div2_left (n : ℕ) : (left n).div2 = n := Nat.div2_bit0 n
@[simp] theorem div2_right (n : ℕ) : (right n).div2 = n := Nat.div2_bit1 n
@[simp] theorem bodd_left (n : ℕ) : (left n).bodd = false := Nat.bodd_bit false n
@[simp] theorem bodd_right (n : ℕ) : (right n).bodd = true := Nat.bodd_bit true n

theorem left_rec : Primrec left := nat_mul.comp (const 2) .id
theorem right_rec : Primrec right := nat_add.comp left_rec (const 1)

def tag (k n : ℕ) : ℕ := (right^[k]) (left n)

@[simp] theorem tag_zero (n : ℕ) : tag 0 n = left n := rfl
@[simp] theorem tag_succ (k n : ℕ) : tag (k + 1) n = right (tag k n) := by
  rw [tag, Function.iterate_succ', Function.comp_apply, tag]

theorem tag_rec (k : ℕ) : Primrec (tag k) := by
  induction k with
  | zero => exact left_rec
  | succ k ih => exact (right_rec.comp ih).of_eq fun n => (tag_succ k n).symm

/-- Evaluate a sum branch on an untyped numeric input. -/
def branch {A B : Type} (f g : A → ℕ → B) (a : A) (n : ℕ) : B :=
  bif n.bodd then g a n.div2 else f a n.div2

@[simp] theorem branch_left {A B : Type} (f g : A → ℕ → B) (a : A) (n : ℕ) :
    branch f g a (left n) = f a n := by simp [branch]

@[simp] theorem branch_right {A B : Type} (f g : A → ℕ → B) (a : A) (n : ℕ) :
    branch f g a (right n) = g a n := by simp [branch]

theorem branch_rec {A B : Type} [Primcodable A] [Primcodable B]
    (f g : A → ℕ → B) (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec₂ (branch f g) :=
  Primrec.cond (nat_bodd.comp snd) (hg.comp fst (nat_div2.comp snd))
    (hf.comp fst (nat_div2.comp snd))

section Correspondence

variable {I K : Type} [Encodable I] [Encodable K] (r : K → List I)

-- These formulas use the existing encodable instances, rather than merely a bijection.
theorem x_code (i : I) : encode (Var.x (rels := r) i) = tag 0 (encode i) := rfl
theorem y_code (i : I) : encode (Var.y (rels := r) i) = tag 1 (encode i) := rfl
theorem b_code (i j : I) :
    encode (Var.b (rels := r) i j) = tag 2 (Nat.pair (encode i) (encode j)) := rfl
theorem s_code : encode (Var.s (rels := r)) = tag 3 0 := rfl
theorem d_code (b : Bool) : encode (Var.d (rels := r) b) = tag 4 (encode b) := rfl
theorem z_code (i : I) : encode (Var.z (rels := r) i) = tag 5 (encode i) := rfl
theorem mid_code (k : K) (b : Bool) (i : Fin ((r k).length + 1)) :
    encode (Var.mid (rels := r) k b i) = tag 6 (Nat.pair (encode k) (Nat.pair (encode b) i)) :=
  rfl
theorem t_code : encode (Var.t (rels := r)) = tag 7 0 := rfl
theorem jprime_code : encode (Var.jprime (rels := r)) = (right^[8]) 0 := rfl

end Correspondence

section Gadgets

variable {V C : Type} [Encodable V] [Encodable C]

theorem nice_old_code (v : V) : encode (NiceVar.old (C := C) v) = tag 0 (encode v) := rfl
theorem nice_y_code (v : V) : encode (NiceVar.y (C := C) v) = tag 1 (encode v) := rfl
theorem nice_z_code (v : V) : encode (NiceVar.z (C := C) v) = tag 2 (encode v) := rfl
theorem nice_w_code (v : V) : encode (NiceVar.w (C := C) v) = tag 3 (encode v) := rfl
theorem nice_f_code : encode (NiceVar.f (V := V) (C := C)) = tag 4 0 := rfl
theorem nice_cross_code (c : C) :
    encode (NiceVar.cross (V := V) c) = (right^[5]) (encode c) := rfl
theorem six_old_code (v : V) : encode (SixVar.old (C := C) v) = left (encode v) := rfl
theorem six_aux_code (c : C) (i : Fin 7) :
    encode (SixVar.aux (V := V) c i) = right (Nat.pair (encode c) i) := rfl

end Gadgets

end Papers.LowTotalDegree.BCSHalting.BaseLayoutNumericCodes
