module

public import Papers.LowTotalDegree.BCSHalting.ExecutableVerifierRows
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Finite arithmetic can be supplied as ordinary vectors on numeric
labels. Certification against a mathematical field is erased at runtime;
casts, powers and division use only the stored arithmetic columns. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables

open scoped NNRat

/-- Finite wire data for the basic field operations. -/
structure Tables (q : ℕ) where
  zero : Fin q
  one : Fin q
  addition : Vector (Vector (Fin q) q) q
  product : Vector (Vector (Fin q) q) q
  negative : Vector (Fin q) q
  inverse : Vector (Fin q) q

variable {q : ℕ}

def Tables.add (T : Tables q) (x y : Fin q) : Fin q := (T.addition.get x).get y
def Tables.mul (T : Tables q) (x y : Fin q) : Fin q := (T.product.get x).get y
def Tables.neg (T : Tables q) (x : Fin q) : Fin q := T.negative.get x
def Tables.inv (T : Tables q) (x : Fin q) : Fin q := T.inverse.get x

def Tables.sub (T : Tables q) (x y : Fin q) : Fin q := T.add x (T.neg y)
def Tables.div (T : Tables q) (x y : Fin q) : Fin q := T.mul x (T.inv y)

def Tables.nat (T : Tables q) : ℕ → Fin q
  | 0 => T.zero
  | n+1 => T.add (T.nat n) T.one

def Tables.int (T : Tables q) : ℤ → Fin q
  | .ofNat n => T.nat n
  | .negSucc n => T.neg (T.nat (n+1))

def Tables.pow (T : Tables q) (x : Fin q) : ℕ → Fin q
  | 0 => T.one
  | n+1 => T.mul (T.pow x n) x

def Tables.zpow (T : Tables q) (x : Fin q) : ℤ → Fin q
  | .ofNat n => T.pow x n
  | .negSucc n => T.inv (T.pow x (n+1))

def Tables.nnrat (T : Tables q) (x : ℚ≥0) : Fin q := T.div (T.nat x.num) (T.nat x.den)
def Tables.rat (T : Tables q) (x : ℚ) : Fin q := T.div (T.int x.num) (T.nat x.den)

variable {K : Type} [Field K]

structure Valid (T : Tables q) (e : Fin q ≃ K) : Prop where
  zero : e T.zero = 0
  one : e T.one = 1
  add : ∀ x y, e (T.add x y) = e x + e y
  mul : ∀ x y, e (T.mul x y) = e x * e y
  neg : ∀ x, e (T.neg x) = -e x
  inv : ∀ x, e (T.inv x) = (e x)⁻¹

theorem Valid.sub {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (x y : Fin q) :
    e (T.sub x y) = e x - e y := by rw [Tables.sub, h.add, h.neg, sub_eq_add_neg]

theorem Valid.div {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (x y : Fin q) :
    e (T.div x y) = e x / e y := by rw [Tables.div, h.mul, h.inv, div_eq_mul_inv]

theorem Valid.nat {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (n : ℕ) :
    e (T.nat n) = (n : K) := by
  induction n with
  | zero => simpa only [Tables.nat, Nat.cast_zero] using h.zero
  | succ n ih => rw [Tables.nat, h.add, h.one, ih, Nat.cast_succ]

theorem Valid.int {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (n : ℤ) :
    e (T.int n) = (n : K) := by
  cases n with
  | ofNat n => exact (h.nat n).trans (Int.cast_natCast n).symm
  | negSucc n => rw [Tables.int, h.neg, h.nat, Int.cast_negSucc, Nat.cast_succ]

theorem Valid.pow {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (x : Fin q) (n : ℕ) :
    e (T.pow x n) = e x ^ n := by
  induction n with
  | zero => simpa only [pow_zero, Tables.pow] using h.one
  | succ n ih => rw [Tables.pow, h.mul, ih, pow_succ]

theorem Valid.zpow {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (x : Fin q) (n : ℤ) :
    e (T.zpow x n) = e x ^ n := by
  cases n with
  | ofNat n => exact (h.pow x n).trans (zpow_natCast (e x) n).symm
  | negSucc n => rw [Tables.zpow, h.inv, h.pow, zpow_negSucc]

theorem Valid.nnrat {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (n : ℚ≥0) :
    e (T.nnrat n) = (n : K) := by rw [Tables.nnrat, h.div, h.nat, h.nat, NNRat.cast_def]

theorem Valid.rat {T : Tables q} {e : Fin q ≃ K} (h : Valid T e) (n : ℚ) :
    e (T.rat n) = (n : K) := by rw [Tables.rat, h.div, h.int, h.nat, Rat.cast_def]

/-- The returned field record computes through the table, never through
the field it was certified against. -/
@[instance_reducible] def field (T : Tables q) (e : Fin q ≃ K) (h : Valid T e) : Field (Fin q) := by
  letI : Zero (Fin q) := ⟨T.zero⟩
  letI : One (Fin q) := ⟨T.one⟩
  letI : Add (Fin q) := ⟨T.add⟩
  letI : Mul (Fin q) := ⟨T.mul⟩
  letI : Neg (Fin q) := ⟨T.neg⟩
  letI : Sub (Fin q) := ⟨T.sub⟩
  letI : Inv (Fin q) := ⟨T.inv⟩
  letI : Div (Fin q) := ⟨T.div⟩
  letI : NatCast (Fin q) := ⟨T.nat⟩
  letI : IntCast (Fin q) := ⟨T.int⟩
  letI : NNRatCast (Fin q) := ⟨T.nnrat⟩
  letI : RatCast (Fin q) := ⟨T.rat⟩
  letI : Pow (Fin q) ℕ := ⟨T.pow⟩
  letI : Pow (Fin q) ℤ := ⟨T.zpow⟩
  letI : SMul ℕ (Fin q) := ⟨fun n x => T.mul (T.nat n) x⟩
  letI : SMul ℤ (Fin q) := ⟨fun n x => T.mul (T.int n) x⟩
  letI : SMul ℚ≥0 (Fin q) := ⟨fun n x => T.mul (T.nnrat n) x⟩
  letI : SMul ℚ (Fin q) := ⟨fun n x => T.mul (T.rat n) x⟩
  refine e.injective.field e h.zero h.one h.add h.mul h.neg h.sub h.inv h.div
    ?_ ?_ ?_ ?_ h.pow h.zpow h.nat h.int h.nnrat h.rat
  · intro n x
    change e (T.mul (T.nat n) x) = n • e x
    rw [h.mul, h.nat, nsmul_eq_mul]
  · intro n x
    change e (T.mul (T.int n) x) = n • e x
    rw [h.mul, h.int, zsmul_eq_mul]
  · intro n x
    change e (T.mul (T.nnrat n) x) = n • e x
    rw [h.mul, h.nnrat, NNRat.smul_def]
  · intro n x
    change e (T.mul (T.rat n) x) = n • e x
    rw [h.mul, h.rat, Rat.smul_def]

private theorem get_ofFn {α : Type} (f : Fin q → α) (i : Fin q) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

/-- Tabulate an existing field. With an executable source field this
function also builds the literal table data. -/
def make (e : Fin q ≃ K) : Tables q :=
  ⟨e.symm 0, e.symm 1, .ofFn (fun x => .ofFn (fun y => e.symm (e x + e y))),
    .ofFn (fun x => .ofFn (fun y => e.symm (e x * e y))),
    .ofFn (fun x => e.symm (-e x)), .ofFn (fun x => e.symm (e x)⁻¹)⟩

theorem valid_make (e : Fin q ≃ K) : Valid (make e) e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.apply_symm_apply 0
  · exact e.apply_symm_apply 1
  · intro x y; simp [make, Tables.add, get_ofFn]
  · intro x y; simp [make, Tables.mul, get_ofFn]
  · intro x; simp [make, Tables.neg, get_ofFn]
  · intro x; simp [make, Tables.inv, get_ofFn]

/-- A correct choice of literal table data exists independently of the
machine input and its row widths. -/
theorem exists_valid (e : Fin q ≃ K) : ∃ T : Tables q, Valid T e :=
  ⟨make e, valid_make e⟩

/-- A separate numeric label type avoids silently inheriting ordinary
modular arithmetic on Lean's `Fin` type. -/
structure Label (q : ℕ) where
  val : Fin q
  deriving DecidableEq

def labelEquiv : Label q ≃ Fin q where
  toFun := Label.val
  invFun := Label.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Label q) := Fintype.ofEquiv (Fin q) labelEquiv.symm

@[instance_reducible] def labelField (T : Tables q) (e : Fin q ≃ K) (h : Valid T e) :
    Field (Label q) :=
  @Equiv.field (Label q) (Fin q) labelEquiv (field T e h)

def ringEquiv (T : Tables q) (e : Fin q ≃ K) (h : Valid T e) :
    letI := labelField T e h
    Label q ≃+* K := by
  letI := labelField T e h
  exact { labelEquiv.trans e with
    map_add' := fun x y => h.add x.val y.val
    map_mul' := fun x y => h.mul x.val y.val }

theorem charTwo [CharP K 2] (T : Tables q) (e : Fin q ≃ K) (h : Valid T e) :
    letI := labelField T e h
    CharP (Label q) 2 := by
  let := labelField T e h
  exact ((ringEquiv T e h).toRingHom.charP_iff_charP 2).mpr inferInstance

@[instance_reducible] def algebra [CharP K 2] (T : Tables q) (e : Fin q ≃ K) (h : Valid T e) :
    letI := labelField T e h
    Algebra (ZMod 2) (Label q) := by
  letI := labelField T e h
  letI := charTwo T e h
  exact ZMod.algebra (Label q) 2

/-- Complete fixed field data: arithmetic vectors and one Boolean trace
column. The consistency claims are erased before running the compiler. -/
structure Certified (q : ℕ) (K : Type) [Field K] [CharP K 2] (e : Fin q ≃ K) where
  tables : Tables q
  valid : Valid tables e
  trace : Vector Bool q
  trace_correct :
    letI := labelField tables e valid
    letI := algebra tables e valid
    ∀ z : Label q, trace.get z.val = decide (Algebra.trace (ZMod 2) (Label q) z ≠ 0)

theorem exists_certified [CharP K 2] (e : Fin q ≃ K) : Nonempty (Certified q K e) := by
  obtain ⟨T, h⟩ := exists_valid e
  let := labelField T e h
  let := algebra T e h
  exact ⟨⟨T, h, .ofFn (fun z => decide (Algebra.trace (ZMod 2) (Label q) ⟨z⟩ ≠ 0)),
    fun z => by simp [get_ofFn]⟩⟩

/-- The mathematical Galois field admits certified arithmetic and trace
wire data fixed independently of any input machine. -/
theorem exists_galois_field_tables (n : ℕ) (hn : n ≠ 0) :
    ∃ e : Fin (2 ^ n) ≃ GaloisField 2 n, Nonempty (Certified (2 ^ n) (GaloisField 2 n) e) := by
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  let e : GaloisField 2 n ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq
      (by simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 n hn)
  exact ⟨e.symm, exists_certified e.symm⟩

/-- Degree thirteen meets the manuscript's fixed degree-one field
threshold when the absolute field constant is instantiated as 3200. -/
theorem exists_pinned_tables :
    ∃ e : Fin 8192 ≃ GaloisField 2 13, Nonempty (Certified 8192 (GaloisField 2 13) e) :=
  exists_galois_field_tables 13 (by decide)

open BaseToRevisedVerifier

variable {X V : Type} [Fintype X] [Fintype V] [Encodable X] [Encodable V]
  [LinearOrder V] [Nonempty X]

set_option synthInstance.maxSize 512 in
/-- Run Section 9 using only literal finite-field wire data and the base
layout. The comparison with the mathematical source field is a proof. -/
def serializeBase [CharP K 2] {e : Fin q ≃ K} (P : Certified q K e)
    (D : BaseGame.Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :
    List VerifierWireFormat.WireRow := by
  letI := labelField P.tables e P.valid
  letI := charTwo P.tables e P.valid
  letI := algebra P.tables e P.valid
  exact ExecutableVerifierRows.serializeBase labelEquiv
    ⟨fun z => P.trace.get z.val, P.trace_correct⟩ D C g hC hg

end Papers.LowTotalDegree.BCSHalting.ExecutableFieldTables
