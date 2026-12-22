module

public import Papers.LowTotalDegree.ProjectionPCPNativeRelabel
public import Papers.LowTotalDegree.ProjectionPCPDecodedWire
import Mathlib.Tactic

/-! The short binary-labelled projection wire has game semantics of its
own. Its independent active alphabets are recovered from its two columns. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPIndexedWire

open Finset QuantumParallelRepetition Turing.MultiTapeTM
open ProjectionPCPNativeRelabel ProjectionPCPNativeTableUnpack ProjectionPCPNativeTicketTable
open ProjectionPCPVisibleTableRead

abbrev Wire := ℕ × List IndexedRow

def fromWire (t : ProjectionPCPDecodedWire.Wire) : Wire :=
  relabelTable (t.1, typedRows t)

def rawEncoding : ProjectionPCPDecodedWire.Wire ↪ List Bool :=
  encPair encNat ticketsEncoding

def encoding : Wire ↪ List Bool := encPair encNat indexedRowsEncoding

theorem fromWire_polytime : ComputableInPolyTime fromWire rawEncoding encoding :=
  relabelTable_polytime.comp
    ((ComputableInPolyTime.fst encNat ticketsEncoding).prod typedRows_polytime)

@[simp] theorem fromWire_denominator (t : ProjectionPCPDecodedWire.Wire) :
    (fromWire t).1 = t.1 := rfl

def rowImage (t : ProjectionPCPDecodedWire.Wire) (r : Row) : IndexedRow :=
  row (typedRows t) (unpackTyped r)

theorem fromWire_rows (t : ProjectionPCPDecodedWire.Wire) :
    (fromWire t).2 = t.2.map (rowImage t) := by
  simp only [fromWire, relabelTable, ProjectionPCPNativeRelabel.relabel, typedRows, List.map_map,
    Function.comp_def]
  rfl

def leftIndices (u : Wire) : Finset ℕ := (u.2.map Prod.fst).toFinset
def rightIndices (u : Wire) : Finset ℕ := (u.2.map (fun r => r.2.1)).toFinset

abbrev Alice (u : Wire) := {n // n ∈ leftIndices u}
abbrev Bob (u : Wire) := {n // n ∈ rightIndices u}

def rowMatches (x y : ℕ) (c : Column) (r : IndexedRow) : Bool :=
  decide (r.1 = x ∧ r.2.1 = y ∧ r.2.2.1 = c)

def candidate (u : Wire) (x y : ℕ) (c : Column) : ℚ :=
  match u.2.find? (rowMatches x y c) with
  | none => 0
  | some r => (r.2.2.2 : ℚ) / (u.1 : ℚ)

def readMass (u : Wire) (x y : ℕ) : ℚ :=
  ∑ c : Column, candidate u x y c

def oneMass (u : Wire) (x y : ℕ) (a : Fin 4) : ℚ :=
  ∑ c : Column, if c a then candidate u x y c else 0

def readBit (u : Wire) (x y : ℕ) (a : Fin 4) : Bool :=
  decide (0 < oneMass u x y a)

def Valid (u : Wire) : Prop :=
  (∑ x : Alice u, ∑ y : Bob u, (readMass u x.val y.val : ℝ)) = 1

theorem readMass_nonneg (u : Wire) (x y : ℕ) : 0 ≤ readMass u x y := by
  apply sum_nonneg
  intro c _
  unfold candidate
  split
  · exact le_rfl
  · positivity

def asGame {B : Type} [Fintype B] (be : B ≃ Bool) (u : Wire) (h : Valid u) :
    Game (Alice u) (Bob u) (Fin 4) B where
  questionWeight x y := readMass u x.val y.val
  weight_nonneg x y := by exact_mod_cast readMass_nonneg u x.val y.val
  weight_normalized := h
  predicate x y a b := decide (readBit u x.val y.val a = be b)

theorem isProjection {B : Type} [Fintype B] (be : B ≃ Bool) (u : Wire) (h : Valid u)
    (x : Alice u) (y : Bob u) (a : Fin 4) :
    ∃! b, (asGame be u h).predicate x y a b = true := by
  let r := readBit u x.val y.val a
  refine ⟨be.symm r, ?_, ?_⟩
  · change decide (r = be (be.symm r)) = true
    simp
  · intro b hb
    apply be.injective
    change decide (r = be b) = true at hb
    rw [Equiv.apply_symm_apply]
    exact (of_decide_eq_true hb).symm

theorem alice_length (t : ProjectionPCPDecodedWire.Wire) (x : Alice (fromWire t)) :
    (encNat x.val).length ≤ Nat.clog 2 t.2.length := by
  obtain ⟨r, hr, hx⟩ := List.mem_map.mp ((List.mem_toFinset).mp x.property)
  have hb := (emitted_question_length (typedRows t) hr).1
  rw [← hx]
  simpa only [typedRows, List.length_map] using hb

theorem bob_length (t : ProjectionPCPDecodedWire.Wire) (y : Bob (fromWire t)) :
    (encNat y.val).length ≤ Nat.clog 2 t.2.length := by
  obtain ⟨r, hr, hy⟩ := List.mem_map.mp ((List.mem_toFinset).mp y.property)
  have hb := (emitted_question_length (typedRows t) hr).2
  rw [← hy]
  simpa only [typedRows, List.length_map] using hb

end Papers.LowTotalDegree.ProjectionPCPIndexedWire
