module

public import Papers.LowTotalDegree.BCSHalting.ExecutableTrueIdentities
public import Papers.LowTotalDegree.BCSHalting.MatrixSOSKazhdanInputs
import Mathlib.Tactic

/-! First-shortest words in a fixed finite alphabet. Word equality is
tested in the actual matrix group; names therefore never depend on the
machine input or precision at which an element was first requested. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalWords

open MatrixMachineWitness MatrixRationalSOSSearch
open ExecutableTrueIdentities
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)

variable {I : Type}

noncomputable def actual (n : ℕ) (w : Word (Letter n)) : MatrixGroupGeneration.G n :=
  value (letterValue n (FreeAlgebra.ι (ZMod 2))) w

def wordMatches (n : ℕ) (label : I → Letter n) (target : Word (Letter n)) (w : Word I) : Bool :=
  ExecutableMatrixWord.trueWord n (relabel label w ++ wordInverse target)

theorem matches_spec (n : ℕ) (label : I → Letter n) (target : Word (Letter n)) (w : Word I) :
    wordMatches n label target w = true ↔ actual n (relabel label w) = actual n target := by
  rw [wordMatches, ExecutableMatrixWord.trueWord_iff, value_append,
    value_wordInverse, mul_inv_eq_one]
  rfl

variable [Fintype I] [Encodable I]

def atLength (n : ℕ) (label : I → Letter n) (target : Word (Letter n)) (k : ℕ) :
    Option (Word I) :=
  (exactWords (Encodable.sortedUniv (I × Bool)) k).find? (wordMatches n label target)

theorem atLength_spec (n : ℕ) (label : I → Letter n) (target : Word (Letter n)) (k : ℕ) :
    (atLength n label target k).isSome ↔
      ∃ w : Word I, w.length = k ∧ actual n (relabel label w) = actual n target := by
  simp [atLength, mem_exactWords, matches_spec]

theorem exists_atLength (n : ℕ) (label : I → Letter n) (target : Word (Letter n))
    (h : ∃ w, actual n (relabel label w) = actual n target) :
    ∃ k, (atLength n label target k).isSome := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.length, (atLength_spec n label target _).mpr ⟨w, rfl, hw⟩⟩

def chosenLength (n : ℕ) (label : I → Letter n) (target : Word (Letter n))
    (h : ∃ w, actual n (relabel label w) = actual n target) : ℕ :=
  Nat.find (exists_atLength n label target h)

def name (n : ℕ) (label : I → Letter n) (target : Word (Letter n))
    (h : ∃ w, actual n (relabel label w) = actual n target) : Word I :=
  (atLength n label target (chosenLength n label target h)).getD []

theorem name_spec (n : ℕ) (label : I → Letter n) (target : Word (Letter n))
    (h : ∃ w, actual n (relabel label w) = actual n target) :
    actual n (relabel label (name n label target h)) = actual n target := by
  have hs : (atLength n label target (chosenLength n label target h)).isSome :=
    Nat.find_spec (exists_atLength n label target h)
  unfold name
  cases he : atLength n label target (chosenLength n label target h) with
  | none => simp [he] at hs
  | some w =>
    exact (matches_spec n label target w).mp (List.find?_some he)

theorem name_eq (n : ℕ) (label : I → Letter n) {t u : Word (Letter n)}
    (ht : ∃ w, actual n (relabel label w) = actual n t)
    (hu : ∃ w, actual n (relabel label w) = actual n u) (he : actual n t = actual n u) :
    name n label t ht = name n label u hu := by
  have hm (w : Word I) : wordMatches n label t w = wordMatches n label u w :=
    Bool.eq_iff_iff.mpr (by rw [matches_spec, matches_spec, he])
  have ha : atLength n label t = atLength n label u := by
    funext k
    unfold atLength
    simp_rw [hm]
  have hl : chosenLength n label t ht = chosenLength n label u hu := by
    apply le_antisymm
    · apply Nat.find_min' (exists_atLength n label t ht)
      rw [ha]
      exact Nat.find_spec (exists_atLength n label u hu)
    · apply Nat.find_min' (exists_atLength n label u hu)
      rw [← ha]
      exact Nat.find_spec (exists_atLength n label t ht)
  simp only [name, ha, hl]

end Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalWords
