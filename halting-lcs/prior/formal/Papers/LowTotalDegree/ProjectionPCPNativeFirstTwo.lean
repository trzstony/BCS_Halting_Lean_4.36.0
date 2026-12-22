module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! The first two distinct canonical numeric point labels of a line,
computed in polynomial time from its possibly repeated point list. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPNativeFirstTwo

open Turing.MultiTapeTM Finset

def listNatEncoding : List ℕ ↪ List Bool := encList encNat

def minimal (p : List ℕ × ℕ) : Bool :=
  !(p.1.any fun b => decide (b < p.2))

theorem minimal_polytime :
    ComputableInPolyTime minimal (encPair listNatEncoding encNat) encBool := by
  apply ComputableInPolyTime.bool_not.comp
  unfold listNatEncoding
  apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _)
  apply ComputableInPolyTime.binary_lt'
  · fun_prop
  · fun_prop

def nativeLeast (xs : List ℕ) : Option ℕ :=
  xs.find? (fun a => minimal (xs, a))

theorem nativeLeast_polytime :
    ComputableInPolyTime nativeLeast listNatEncoding (encOption encNat) :=
  ComputableInPolyTime.findWithInput .id' minimal_polytime

def withoutPoint (p : List ℕ × ℕ) : List ℕ :=
  p.1.filter (fun b => !(b == p.2))

theorem withoutPoint_polytime :
    ComputableInPolyTime withoutPoint (encPair listNatEncoding encNat) listNatEncoding := by
  unfold withoutPoint listNatEncoding
  apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _)
  apply ComputableInPolyTime.bool_not.comp
  fun_prop

def second (p : List ℕ × ℕ) : Option (ℕ × ℕ) :=
  (nativeLeast (withoutPoint p)).map (fun b => (p.2, b))

theorem second_polytime :
    ComputableInPolyTime second (encPair listNatEncoding encNat)
      (encOption (encPair encNat encNat)) := by
  apply (nativeLeast_polytime.comp withoutPoint_polytime).optionMapWithInput
  unfold listNatEncoding
  fun_prop

def nativeFirstTwo (xs : List ℕ) : Option (ℕ × ℕ) :=
  (nativeLeast xs).elim none (fun a => second (xs, a))

theorem nativeFirstTwo_polytime :
    ComputableInPolyTime nativeFirstTwo listNatEncoding (encOption (encPair encNat encNat)) :=
  nativeLeast_polytime.optionElimWithInput (.const none) second_polytime

theorem minimal_iff (xs : List ℕ) (a : ℕ) :
    minimal (xs, a) = true ↔ ∀ b ∈ xs, a ≤ b := by
  simp [minimal, List.any_eq_false, not_lt]

theorem nativeLeast_eq_min (xs : List ℕ) (h : xs.toFinset.Nonempty) :
    nativeLeast xs = some (xs.toFinset.min' h) := by
  have hmem : xs.toFinset.min' h ∈ xs := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have hwin : minimal (xs, xs.toFinset.min' h) = true :=
    (minimal_iff _ _).mpr (fun b hb => Finset.min'_le _ _ (List.mem_toFinset.mpr hb))
  unfold nativeLeast
  cases he : xs.find? (fun a => minimal (xs, a)) with
  | none => exact False.elim ((List.find?_eq_none.mp he) _ hmem hwin)
  | some a =>
    have hm := List.mem_of_find?_eq_some he
    have hp : minimal (xs, a) = true := List.find?_some (p := fun a => minimal (xs, a)) he
    congr 1
    exact le_antisymm ((minimal_iff _ _).mp hp _ hmem)
      (Finset.min'_le _ _ (List.mem_toFinset.mpr hm))

theorem withoutPoint_set (xs : List ℕ) (a : ℕ) :
    (withoutPoint (xs, a)).toFinset = xs.toFinset.erase a := by
  ext b
  simp [withoutPoint, and_comm]

theorem nativeFirstTwo_exact (xs : List ℕ) (h : xs.toFinset.Nonempty)
    (h' : (xs.toFinset.erase (xs.toFinset.min' h)).Nonempty) :
    nativeFirstTwo xs =
      some (xs.toFinset.min' h, (xs.toFinset.erase (xs.toFinset.min' h)).min' h') := by
  unfold nativeFirstTwo
  rw [nativeLeast_eq_min xs h]
  change second (xs, xs.toFinset.min' h) = _
  unfold second
  have htail : (withoutPoint (xs, xs.toFinset.min' h)).toFinset.Nonempty :=
    (withoutPoint_set xs _).symm ▸ h'
  rw [nativeLeast_eq_min _ htail]
  simp only [Option.map_some]
  congr 2
  revert htail
  rw [withoutPoint_set]
  intro hnew
  rfl

end Papers.LowTotalDegree.ProjectionPCPNativeFirstTwo
