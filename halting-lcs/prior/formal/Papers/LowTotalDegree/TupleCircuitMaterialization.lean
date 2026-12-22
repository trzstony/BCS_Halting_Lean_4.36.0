module

public import Papers.LowTotalDegree.TupleRawCircuit
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Deterministic compilation of the source gate list to actual fixed-width
Boolean wire records. The measure counts list cells inspected, charged
bounded-index operations, and output bits written. It is separate from
the cost of producing the source list and from Turing-machine simulation. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset

variable {A : Type}

/-- Total sequential index lookup, with one inspected-cell charge per step
including an unsuccessful final empty-list check. -/
def chargedListGet (default : A) : List A → ℕ → A × ℕ
  | [], _ => (default, 1)
  | a :: _, 0 => (a, 1)
  | _ :: xs, k + 1 =>
    let r := chargedListGet default xs k
    (r.1, r.2 + 1)

theorem chargedListGet_exact (default : A) (xs : List A) (k : ℕ) :
    (chargedListGet default xs k).1 = xs.getD k default := by
  induction xs generalizing k with
  | nil => simp [chargedListGet]
  | cons x xs ih => cases k <;> simp [chargedListGet, ih]

theorem chargedListGet_cost (default : A) (xs : List A) (k : ℕ) :
    (chargedListGet default xs k).2 ≤ k + 1 := by
  induction xs generalizing k with
  | nil => simp [chargedListGet]
  | cons x xs ih =>
    cases k with
    | zero => exact le_rfl
    | succ k => exact Nat.add_le_add_right (ih k) 1

/-- Fixed, low-bit-first representation, with no truncation of a legal wire
index. -/
def circuitIndexBits (n : ℕ) (i : Fin n) : Vector Bool (Nat.size n) :=
  Vector.ofFn fun k => i.val.testBit k.val

theorem circuitIndexBits_injective (n : ℕ) : Function.Injective (circuitIndexBits n) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < Nat.size n
  · have hh := congrArg (fun v : Vector Bool (Nat.size n) => v.get ⟨k, hk⟩) hab
    change (Vector.ofFn fun i : Fin (Nat.size n) => a.val.testBit i.val)[k] =
      (Vector.ofFn fun i : Fin (Nat.size n) => b.val.testBit i.val)[k] at hh
    rwa [Vector.getElem_ofFn hk, Vector.getElem_ofFn hk] at hh
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)
    have ha := Nat.testBit_lt_two_pow ((a.isLt.trans (Nat.lt_size_self n)).trans_le hp)
    have hb := Nat.testBit_lt_two_pow ((b.isLt.trans (Nat.lt_size_self n)).trans_le hp)
    exact ha.trans hb.symm

/-- Three fixed-width wire indices and the full four-entry gate truth table. -/
structure CircuitWireRow (n : ℕ) where
  input₀ : Vector Bool (Nat.size n)
  input₁ : Vector Bool (Nat.size n)
  output : Vector Bool (Nat.size n)
  truth : Vector Bool 4

def truthBits (g : Bool → Bool → Bool) : Vector Bool 4 :=
  Vector.ofFn fun j => g (j.val.testBit 0) (j.val.testBit 1)

theorem truthBits_injective : Function.Injective truthBits := by
  intro a b hab
  funext x y
  let i : Fin 4 := ⟨x.toNat + 2 * y.toNat, by cases x <;> cases y <;> decide⟩
  have hh := congrArg (fun v : Vector Bool 4 => v.get i) hab
  change (truthBits a)[i.val] = (truthBits b)[i.val] at hh
  rw [truthBits, Vector.getElem_ofFn i.isLt, truthBits, Vector.getElem_ofFn i.isLt] at hh
  have hi₀ : i.val.testBit 0 = x := by cases x <;> cases y <;> decide
  have hi₁ : i.val.testBit 1 = y := by cases x <;> cases y <;> decide
  rwa [hi₀, hi₁] at hh

/-- Lower one guarded gate with strict topological references. -/
def encodedOrderedRow {n s : ℕ} (hn : 0 < n) (j : Fin s) (g : OrderedGate n j.val) :
    CircuitWireRow (n + s) :=
  let r := g.checkedInputs (OrderedCircuit.inputWire s ⟨0, hn⟩) (OrderedCircuit.inputWire s)
    (OrderedCircuit.valueWire n ∘ OrderedCircuit.earlier j)
  ⟨circuitIndexBits (n + s) r.1, circuitIndexBits (n + s) r.2.1,
    circuitIndexBits (n + s) (OrderedCircuit.valueWire n j), truthBits r.2.2⟩

/-- The serialized circuit retains the exact wires, truth tables and output of
the checked lowering; padding preserves all earlier source gate rows. -/
structure CircuitWireImage (n s : ℕ) where
  gates : Vector (CircuitWireRow n) s
  output : Vector Bool (Nat.size n)

def CircuitCheck.wireImage {n s : ℕ} (C : CircuitCheck (Fin n) s) : CircuitWireImage n s :=
  ⟨Vector.ofFn (fun j =>
    ⟨circuitIndexBits n (C.wire j 0), circuitIndexBits n (C.wire j 1),
      circuitIndexBits n (C.wire j 2), truthBits (C.gate j)⟩),
    circuitIndexBits n C.output⟩

theorem CircuitCheck.wireImage_injective (n s : ℕ) :
    Function.Injective (CircuitCheck.wireImage (n := n) (s := s)) := by
  intro A B h
  have hout := circuitIndexBits_injective n (congrArg CircuitWireImage.output h)
  have hg (j : Fin s) :
      (CircuitWireRow.mk (circuitIndexBits n (A.wire j 0))
          (circuitIndexBits n (A.wire j 1)) (circuitIndexBits n (A.wire j 2))
          (truthBits (A.gate j))) =
        (CircuitWireRow.mk (circuitIndexBits n (B.wire j 0))
          (circuitIndexBits n (B.wire j 1)) (circuitIndexBits n (B.wire j 2))
          (truthBits (B.gate j))) := by
    have hj := congrArg (fun I : CircuitWireImage n s => I.gates.get j) h
    change A.wireImage.gates[j.val] = B.wireImage.gates[j.val] at hj
    rwa [wireImage, wireImage, Vector.getElem_ofFn j.isLt, Vector.getElem_ofFn j.isLt] at hj
  cases A with
  | mk a g o =>
    cases B with
    | mk a' g' o' =>
      congr 1
      · funext j i
        fin_cases i
        · exact circuitIndexBits_injective n (congrArg CircuitWireRow.input₀ (hg j))
        · exact circuitIndexBits_injective n (congrArg CircuitWireRow.input₁ (hg j))
        · exact circuitIndexBits_injective n (congrArg CircuitWireRow.output (hg j))
      · funext j
        exact truthBits_injective (congrArg CircuitWireRow.truth (hg j))

/-- Raw numeric operands actually read by the lowering. -/
def RawClauseGate.indices : RawClauseGate → List ℕ
  | .input i | .not i => [i]
  | .constant _ => []
  | .and a b | .or a b => [a, b]

theorem RawClauseGate.validIndexWidth {n s j : ℕ} {g : RawClauseGate} (hj : j < s)
    (hg : g.valid n j) (i : ℕ) (hi : i ∈ g.indices) :
    Nat.size i ≤ Nat.size (n + s) := by
  apply Nat.size_le_size
  cases g <;> simp_all [RawClauseGate.indices, RawClauseGate.valid] <;> omega

theorem rawCompiledPayloadBound (gs : List RawClauseGate) (n s : ℕ)
    (hg : RawClauseGate.ValidList gs n) (j : Fin s) (i : ℕ)
    (hi : i ∈ (gs.getD j.val (.constant false)).indices) :
    Nat.size i ≤ Nat.size (n + s) := by
  by_cases hj : j.val < gs.length
  · exact RawClauseGate.validIndexWidth j.isLt (hg _ hj) i hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg gs j.val hj] at hi
    simp [RawClauseGate.indices] at hi

/-- Allow two bounded comparisons with two operands each and three bounded
offset computations. The emitted row has three bounded indices and four bits.
This charges bounded source records; malformed arbitrary-width payloads still
have total semantics, without a machine cost claim for reading their bits. -/
def rowLoweringCharge (width : ℕ) : ℕ := 10 * width + 4

/-- Run each lookup and guarded lowering once and materialize the encoded rows.
The header includes the linear list-length scan and fixed-width output checks. -/
def chargedCompileWireImage (gs : List RawClauseGate) (n s : ℕ)
    (hn : 0 < n) (hs : 0 < s) : CircuitWireImage (n + s) s × ℕ :=
  let C := RawClauseGate.compile gs n s hs
  let rs := Vector.ofFn fun j : Fin s =>
    let a := chargedListGet (RawClauseGate.constant false) gs j.val
    (encodedOrderedRow hn j (a.1.guarded n j.val), a.2 + rowLoweringCharge (Nat.size (n + s)))
  (⟨Vector.ofFn (fun j => (rs.get j).1), circuitIndexBits (n + s) (C.toCheck hn).output⟩,
    (∑ j : Fin s, (rs.get j).2) + gs.length + 4 * Nat.size (n + s) + 2)

theorem chargedCompileWireImage_exact (gs : List RawClauseGate) (n s : ℕ)
    (hn : 0 < n) (hs : 0 < s) :
    (chargedCompileWireImage gs n s hn hs).1 =
      ((RawClauseGate.compile gs n s hs).toCheck hn).wireImage := by
  unfold chargedCompileWireImage CircuitCheck.wireImage
  dsimp only
  congr 1
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn hj, Vector.getElem_ofFn hj]
  have hh {B : Type} {f : Fin s → B} (k : Fin s) : (Vector.ofFn f).get k = f k :=
    Vector.getElem_ofFn k.isLt
  rw [hh, chargedListGet_exact]
  rfl

/-- Explicit polynomial bound for the materialization phase; no black-box
claim about the generation of the source list. -/
theorem chargedCompileWireImage_cost (gs : List RawClauseGate) (n s : ℕ)
    (hn : 0 < n) (hs : 0 < s) (hl : gs.length ≤ s) :
    (chargedCompileWireImage gs n s hn hs).2 ≤
      s * (s + rowLoweringCharge (Nat.size (n + s))) + s + 4 * Nat.size (n + s) + 2 := by
  unfold chargedCompileWireImage
  dsimp only
  have hh {B : Type} {f : Fin s → B} (k : Fin s) : (Vector.ofFn f).get k = f k :=
    Vector.getElem_ofFn k.isLt
  simp only [hh]
  have hsum : (∑ j : Fin s,
      ((chargedListGet (RawClauseGate.constant false) gs j.val).2 +
        rowLoweringCharge (Nat.size (n + s)))) ≤
      s * (s + rowLoweringCharge (Nat.size (n + s))) := by
    calc
      _ ≤ ∑ _j : Fin s, (s + rowLoweringCharge (Nat.size (n + s))) := by
        apply sum_le_sum
        intro j _
        exact Nat.add_le_add_right ((chargedListGet_cost _ _ _).trans j.isLt) _
      _ = _ := by simp
  omega

end Papers.LowTotalDegree.Tuple
