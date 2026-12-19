module

public import Papers.LowTotalDegree.ProjectionPCPFieldSampler
import Mathlib.Tactic

/-! Explicit polynomial-cardinality line enumeration, avoiding an
enumeration of all finite subsets of the ambient affine space. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFieldBitLinePacking

open Finset
open BCSHalting LocalVerifierSampler CanonicalVerifierLines

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {q n : ℕ}

def lineCode (e : F ≃ Fin q) (l : Line F n) : Fin (q ^ n) × Fin (q ^ n) :=
  (CanonicalVerifierLines.first e l, CanonicalVerifierLines.second e l)

def decodeLineCode (e : F ≃ Fin q) (c : Fin (q ^ n) × Fin (q ^ n)) : Option (Line F n) :=
  if h : c.2 = c.1 then none
  else
    let a := (pointLabel (n := n) e).symm c.1
    let v := (pointLabel (n := n) e).symm c.2 - a
    some ⟨EndToEnd.line a v, EndToEnd.mem_lines.mpr
      ⟨a, v, sub_ne_zero.mpr (fun he => h ((pointLabel (n := n) e).symm.injective he)), rfl⟩⟩

theorem decode_lineCode (e : F ≃ Fin q) (l : Line F n) :
    decodeLineCode e (lineCode e l) = some l := by
  have h := (mem_erase.mp (second_mem_erase e l)).1
  unfold decodeLineCode
  split
  · rename_i he
    exact (h he).elim
  · exact congrArg some (Subtype.ext (CanonicalVerifierLines.line_eq e l))

theorem lineCode_injective (e : F ≃ Fin q) : Function.Injective (lineCode (n := n) e) := by
  intro l₁ l₂ h
  have he : decodeLineCode e (lineCode e l₁) = decodeLineCode e (lineCode e l₂) :=
    congrArg (decodeLineCode e) h
  rwa [decode_lineCode, decode_lineCode, Option.some.injEq] at he

def rangeLines (e : F ≃ Fin q) : Finset (Line F n) :=
  (univ : Finset (Fin (q ^ n) × Fin (q ^ n))).biUnion fun c =>
    match decodeLineCode e c with
    | none => ∅
    | some l => {l}

theorem mem_rangeLines (e : F ≃ Fin q) (l : Line F n) : l ∈ rangeLines e := by
  unfold rangeLines
  apply mem_biUnion.mpr
  refine ⟨lineCode e l, mem_univ _, ?_⟩
  simp only [decode_lineCode, mem_singleton]

theorem rangeLines_eq_univ (e : F ≃ Fin q) : rangeLines (n := n) e = univ :=
  Finset.eq_univ_of_forall (mem_rangeLines e)

theorem line_count_le_pairs (e : F ≃ Fin q) :
    Fintype.card (Line F n) ≤ q ^ (2 * n) := by
  have h := Fintype.card_le_of_injective _ (lineCode_injective (n := n) e)
  simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul] using h

end Papers.LowTotalDegree.ProjectionPCPFieldBitLinePacking

