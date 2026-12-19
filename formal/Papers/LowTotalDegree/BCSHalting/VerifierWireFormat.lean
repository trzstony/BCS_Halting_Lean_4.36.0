module

public import Papers.LowTotalDegree.BCSHalting.RationalVerifierCode
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Logic.Encodable.Pi

/-! Executable row-list serialization. Only natural-number variable names,
three slots, one parity bit, and a rational row weight are written. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.VerifierWireFormat

open RationalVerifierCode ThreeVariableVerifierCore
open scoped BigOperators

structure WireRow where
  v₀ : ℕ
  v₁ : ℕ
  v₂ : ℕ
  rhs : Bool
  mass : ℚ
  deriving DecidableEq, Repr

def WireRow.atSlot (r : WireRow) (i : Fin 3) : ℕ :=
  if i = 0 then r.v₀ else if i = 1 then r.v₁ else r.v₂

variable {J V : Type} [Fintype J] [Encodable J] [Encodable V]

def encodeRow (C : Code J V) (j : J) : WireRow :=
  ⟨Encodable.encode ((C.row j).1 0), Encodable.encode ((C.row j).1 1),
    Encodable.encode ((C.row j).1 2), (C.row j).2, C.mass j⟩

omit [Encodable J] in
theorem encodeRow_slot (C : Code J V) (j : J) (i : Fin 3) :
    (encodeRow C j).atSlot i = Encodable.encode ((C.row j).1 i) := by
  fin_cases i <;> rfl

omit [Encodable J] in
theorem encodeRow_distinct (C : Code J V) (j : J) :
    Function.Injective (encodeRow C j).atSlot := by
  intro x y h
  rw [encodeRow_slot, encodeRow_slot] at h
  exact C.distinct j (Encodable.encode_injective h)

def serialize (C : Code J V) : List WireRow :=
  (Encodable.sortedUniv J).map (encodeRow C)

theorem mem_serialize (C : Code J V) (r : WireRow) :
    r ∈ serialize C ↔ ∃ j, encodeRow C j = r := by
  simp [serialize]

theorem serialize_distinct (C : Code J V) (r : WireRow) (h : r ∈ serialize C) :
    Function.Injective r.atSlot := by
  obtain ⟨j, rfl⟩ := (mem_serialize C r).mp h
  exact encodeRow_distinct C j

abbrev EquationKey := ℕ × ℕ × ℕ × Bool

def encodeEquation (e : Equation V) : EquationKey :=
  (Encodable.encode (e.1 0), Encodable.encode (e.1 1), Encodable.encode (e.1 2), e.2)

theorem encodeEquation_injective : Function.Injective (encodeEquation (V := V)) := by
  intro x y h
  refine Prod.ext (funext fun i => ?_) (congrArg (fun e => e.2.2.2) h)
  fin_cases i
  · exact Encodable.encode_injective (congrArg Prod.fst h)
  · exact Encodable.encode_injective (congrArg (fun e => e.2.1) h)
  · exact Encodable.encode_injective (congrArg (fun e => e.2.2.1) h)

def WireRow.key (r : WireRow) : EquationKey := (r.v₀, r.v₁, r.v₂, r.rhs)

/-- The list consumer chooses a checked variable uniformly within each row.
Identical visible rows are allowed and their masses add exactly. -/
def wireWeight (rows : List WireRow) (e : EquationKey) (v : ℕ) : ℚ :=
  (rows.map (fun r => ∑ i : Fin 3, if r.key = e ∧ r.atSlot i = v then r.mass / 3 else 0)).sum

theorem sum_sortedUniv (f : J → ℚ) : ((Encodable.sortedUniv J).map f).sum = ∑ j, f j := by
  change (Multiset.map f ((Encodable.sortedUniv J : List J) : Multiset J)).sum = _
  unfold Encodable.sortedUniv
  rw [Finset.sort_eq]
  rfl

theorem wireWeight_eq [DecidableEq V] (C : Code J V) (e : Equation V) (v : V) :
    wireWeight (serialize C) (encodeEquation e) (Encodable.encode v) =
      pairWeight C e v := by
  unfold wireWeight serialize
  rw [List.map_map, sum_sortedUniv, pairWeight, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (if encodeEquation (C.row j) = encodeEquation e ∧
      (encodeRow C j).atSlot i = Encodable.encode v then C.mass j / 3 else 0) = _
  simp only [encodeRow_slot, encodeEquation_injective.eq_iff, Encodable.encode_injective.eq_iff,
    slotMass]

end Papers.LowTotalDegree.BCSHalting.VerifierWireFormat
