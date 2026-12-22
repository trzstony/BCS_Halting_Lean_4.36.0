module

public import Papers.LowTotalDegree.BCSHalting.KassabovMatrix
public import Papers.LowTotalDegree.BCSHalting.TilingSemantics
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting
namespace FourRelatorCompiler

open RelatorExpr
open Kassabov

/-- The fixed alphabet of the four-polynomial presentation. -/
inductive Generator where
  | x | y | z
  deriving DecidableEq, Repr

def generatorCode {m : ℕ} : TilingGenerator m → ℕ
  | .e => 0
  | .v => 1
  | .s j b => 2 + 2*j.val + b.toNat
  | .t j b => 6 + 2*j.val + b.toNat
  | .u i => 10 + i.val
  | .q i => 10 + m + i.val

theorem generatorCode_lt {m} (g : TilingGenerator m) : generatorCode g < 10 + 2*m := by
  cases g with
  | e => simp [generatorCode]
  | v => simp only [generatorCode]; omega
  | s j b | t j b => have hj := j.isLt; cases b <;> simp [generatorCode] <;> omega
  | u i | q i => have hi := i.isLt; simp [generatorCode]; omega

set_option linter.flexible false in
set_option linter.unusedTactic false in
theorem generatorCode_injective (m : ℕ) : Function.Injective (@generatorCode m) := by
  intro a b h
  cases a <;> cases b <;> simp_all only [generatorCode] <;>
    (try omega)
  all_goals
    first
    | rename_i j k l r
      have hj := j.isLt
      have hl := l.isLt
      cases k <;> cases r <;> simp_all <;> omega
    | rename_i j k i
      have hj := j.isLt
      have hi := i.isLt
      cases k <;> simp_all <;> omega
    | rename_i i j k
      have hj := j.isLt
      have hi := i.isLt
      cases k <;> simp_all <;> omega
    | rename_i j k
      have hj := j.isLt
      cases k; simp_all; omega
    | rename_i j k
      have hj := j.isLt
      have hk := k.isLt
      first | (exfalso; omega) | (congr; apply Fin.ext; omega)

def size (T : Wang.TileSet) : ℕ := max 2 (max (10 + 2*T.length) (tilingRelators T).length)

def exponent (T : Wang.TileSet) : ℕ := size T - 1

theorem exponent_succ (T : Wang.TileSet) : exponent T + 1 = size T := by
  have h : 2 ≤ size T := le_max_left _ _
  unfold exponent
  omega

def index (T : Wang.TileSet) (g : TilingGenerator T.length) : Fin (exponent T + 1) :=
  ⟨generatorCode g, by
    rw [exponent_succ]
    exact (generatorCode_lt g).trans_le ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem index_injective (T : Wang.TileSet) : Function.Injective (index T) :=
  fun _ _ h => generatorCode_injective _ (congrArg Fin.val h)

def padded (T : Wang.TileSet) (j : Fin (exponent T + 1)) :
    RelatorExpr (TilingGenerator T.length) := (tilingRelators T).getD j.val 0

theorem padded_vanish_iff (T : Wang.TileSet) {R : Type*} [Ring R]
    (f : TilingGenerator T.length → R) :
    (∀ j, eval f (padded T j) = 0) ↔ ∀ p ∈ tilingRelators T, eval f p = 0 := by
  have hs : (tilingRelators T).length ≤ exponent T + 1 := by
    rw [exponent_succ]
    exact (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · intro h p hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    simpa [padded, List.getD_eq_getElem _ _ j.isLt] using h ⟨j.val, j.isLt.trans_le hs⟩
  · intro h j
    by_cases hj : j.val < (tilingRelators T).length
    · unfold padded
      rw [List.getD_eq_getElem _ _ hj]
      exact h _ (List.getElem_mem hj)
    · simp [padded, Nat.le_of_not_gt hj]

/-- Syntactic powers keep the compiler executable; no free-algebra equality test is used. -/
def powExpr {G : Type} (a : RelatorExpr G) : ℕ → RelatorExpr G
  | 0 => 1
  | n+1 => powExpr a n * a

@[simp] theorem eval_powExpr {G : Type} {R : Type*} [Ring R] (f : G → R)
    (a : RelatorExpr G) (n : ℕ) :
    eval f (powExpr a n) = (eval f a)^n := by
  induction n <;> simp [powExpr, pow_succ, *]

def substExpr {G H : Type} (p : RelatorExpr H) (f : G → RelatorExpr H) :
    RelatorExpr G → RelatorExpr H
  | .one => p
  | .var g => f g
  | .add a b => substExpr p f a + substExpr p f b
  | .sub a b => substExpr p f a - substExpr p f b
  | .mul a b => substExpr p f a * substExpr p f b

theorem eval_substExpr {G H : Type} {R : Type*} [Ring R]
    (v : H → R) (p : RelatorExpr H) (f : G → RelatorExpr H) (g : RelatorExpr G) :
    eval v (substExpr p f g) = evalWithUnit (eval v p) (fun i => eval v (f i)) g := by
  induction g <;> simp [substExpr, evalWithUnit, *]

def X : RelatorExpr Generator := .var .x
def Y : RelatorExpr Generator := .var .y
def Z : RelatorExpr Generator := .var .z

def pivot : RelatorExpr Generator := 1 - Y * X

def witness : RelatorExpr Generator := pivot * Z * pivot

def unitExpr (i j : ℕ) : RelatorExpr Generator :=
  powExpr Y i * pivot * powExpr X j

def payload (T : Wang.TileSet) : RelatorExpr Generator :=
  sum ((List.finRange (exponent T + 1)).map fun j =>
    unitExpr j.val 0 * substExpr pivot (fun g => pivot * Z * unitExpr (index T g).val 0)
      (padded T j))

/-- The four equations, in manuscript order. The fourth is zero-padded to size n. -/
def equations (T : Wang.TileSet) : Fin 4 → RelatorExpr Generator :=
  ![powExpr X (exponent T + 1), powExpr Y (exponent T + 1),
    X * Y + powExpr Y (exponent T) * powExpr X (exponent T) - 1, payload T]

private theorem sum_finRange {R : Type*} [AddCommMonoid R] {n} (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih, Fin.sum_univ_succ]
    rfl

@[simp] theorem eval_pivot {R : Type*} [Ring R] (v : Generator → R) :
    eval v pivot = corner (v .x) (v .y) := rfl

@[simp] theorem eval_witness {R : Type*} [Ring R] (v : Generator → R) :
    eval v witness = extracted (v .x) (v .y) (v .z) 0 :=
  (first_extracted _ _ _).symm

theorem eval_payload {R : Type*} [Ring R] (T : Wang.TileSet) (v : Generator → R) :
    eval v (payload T) = packedSum (v .x) (v .y) (fun j => evalWithUnit
      (corner (v .x) (v .y)) (fun g => extracted (v .x) (v .y) (v .z) (index T g).val)
      (padded T j)) := by
  simp [payload, eval_substExpr, packedSum, sum_finRange, List.map_map, Function.comp_def,
    unitExpr, entry, X, Y, Z, eval, extracted, pivot, corner]

theorem eval_equations_iff {R : Type*} [Ring R] (T : Wang.TileSet) (v : Generator → R) :
    (∀ i, eval v (equations T i) = 0) ↔
      v .x ^ (exponent T + 1) = 0 ∧ v .y ^ (exponent T + 1) = 0 ∧
      v .x * v .y + v .y ^ exponent T * v .x ^ exponent T = 1 ∧ eval v (payload T) = 0 := by
  simp [Fin.forall_fin_succ, equations, X, Y, eval, sub_eq_zero]

/-- Steps 1–4 of the manuscript, with a concrete computable compiler.
The matrix witness and the extracted corner use the same polynomial syntax. -/
theorem doubly_periodic_iff_finite_equation_model (T : Wang.TileSet) :
    Wang.HasDoublyPeriodicTiling T ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (v : Generator → R), eval v witness ≠ 0 ∧ ∀ i, eval v (equations T i) = 0 := by
  classical
  let N := exponent T
  constructor
  · intro h
    obtain ⟨R, hR, hA, hF, ⟨W⟩⟩ := (TilingWitness.doubly_periodic_iff_finite_algebra T).1 h
    let : Finite (TilingGenerator T.length) := Finite.of_injective (index T) (index_injective T)
    let : Fintype (TilingGenerator T.length) :=
      Fintype.ofFinite (α := TilingGenerator T.length)
    let M := Matrix (Fin (N+1)) (Fin (N+1)) R
    let z : M := firstRow (index T) W.assignment
    let v : Generator → M := fun g => match g with
      | .x => up (N+1)
      | .y => down (N+1)
      | .z => z
    have hpad : ∀ j, eval W.assignment (padded T j) = 0 :=
      (padded_vanish_iff T _).2 ((tilingRelators_vanish_iff _ W.nonzero).2 ⟨W, rfl⟩)
    refine ⟨M, inferInstance, inferInstance, inferInstance, v, ?_,
      (eval_equations_iff T v).2 ⟨up_nilpotent _, down_nilpotent _, concrete_shift_relation N, ?_⟩⟩
    · rw [eval_witness]
      change extracted (up (N+1)) (down (N+1)) z (0 : Fin (N+1)).val ≠ 0
      rw [concrete_extracted]
      have hidx : index T .e = 0 := Fin.ext rfl
      have hz0 : z 0 0 = W.e := by
        calc
          z 0 0 = z 0 (index T .e) := congrArg (z 0) hidx.symm
          _ = W.e := firstRow_at _ (index_injective T) W.assignment .e
      rw [hz0]
      intro hz
      apply W.nonzero
      simpa using congrArg (fun A : M => A 0 0) hz
    · rw [eval_payload]
      exact concrete_packed_eq_zero N (index T) (index_injective T) W.assignment (padded T) hpad
  · rintro ⟨R, hR, hA, hF, v, hw, heq⟩
    obtain ⟨hx, hy, hxy, h4⟩ := (eval_equations_iff T v).1 heq
    rw [eval_payload] at h4
    let hp : IsIdempotentElem (corner (v .x) (v .y)) := corner_idem (v .x) (v .y) N hy hxy
    let f : TilingGenerator T.length → hp.Corner := fun g =>
      ⟨extracted (v .x) (v .y) (v .z) (index T g).val,
        extracted_mem _ _ _ N hx hy hxy _⟩
    have he : f .e ≠ 0 := by
      intro hz
      apply hw
      rw [eval_witness]
      exact congrArg Subtype.val hz
    have ha : ∀ j, eval f (padded T j) = 0 :=
      (packed_relators_vanish_iff (v .x) (v .y) (v .z) N hx hy hxy (index T) (padded T)).1 h4
    obtain ⟨W, _⟩ := (tilingRelators_vanish_iff f he).1 ((padded_vanish_iff T f).1 ha)
    rw [Wang.doubly_periodic_iff_finite_torus, ← Wang.axis_periodic_iff_finite_torus]
    let : Finite hp.Corner := Finite.of_injective Subtype.val Subtype.val_injective
    exact W.axis_tiling

/-- The same four polynomials as a unital free-algebra map, separating the
fixed word (1-yx)z(1-yx) in a finite algebra over the two-element field. -/
theorem doubly_periodic_iff_finite_four_relator_model (T : Wang.TileSet) :
    Wang.HasDoublyPeriodicTiling T ↔
      ∃ (R : Type) (_ : Ring R) (_ : Algebra (ZMod 2) R) (_ : Finite R)
        (φ : FreeAlgebra (ZMod 2) Generator →ₐ[ZMod 2] R),
        φ witness.polynomial ≠ 0 ∧ ∀ i, φ (equations T i).polynomial = 0 := by
  rw [doubly_periodic_iff_finite_equation_model]
  constructor
  · rintro ⟨R, hR, hA, hF, v, hw, heq⟩
    exact ⟨R, hR, hA, hF, FreeAlgebra.lift (ZMod 2) v, by simpa using hw,
      fun i => by simpa using heq i⟩
  · rintro ⟨R, hR, hA, hF, φ, hw, heq⟩
    let v := fun g => φ (FreeAlgebra.ι (ZMod 2) g)
    have hl : FreeAlgebra.lift (ZMod 2) v = φ := by
      ext g
      exact FreeAlgebra.lift_ι_apply v g
    refine ⟨R, hR, hA, hF, v, ?_, ?_⟩
    · rw [← lift_polynomial, hl]
      exact hw
    · intro i
      rw [← lift_polynomial, hl]
      exact heq i

end FourRelatorCompiler
end Papers.LowTotalDegree.BCSHalting
