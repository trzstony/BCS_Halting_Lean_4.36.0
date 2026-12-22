module

public import Papers.LowTotalDegree.BCSHalting.ExecutableMatrixWord
import Mathlib.Tactic

/-! A finite envelope for true identities in the fixed generator alphabet.
This enumerates true words of bounded length; the manuscript's precision
tests additionally select and weight identities and supply their certificates. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExecutableTrueIdentities

open MatrixMachineWitness ExecutableMatrixWord
open HaltingGroupWitness (Word value)

def exactWords {L : Type} (letters : List L) : ℕ → List (List L)
  | 0 => [[]]
  | n + 1 => letters.flatMap fun s => (exactWords letters n).map (s :: ·)

theorem mem_exactWords {L : Type} (letters : List L) (n : ℕ) (u : List L) :
    u ∈ exactWords letters n ↔ u.length = n ∧ ∀ s ∈ u, s ∈ letters := by
  induction n generalizing u with
  | zero => cases u <;> simp [exactWords]
  | succ n ih =>
    cases u with
    | nil => simp [exactWords]
    | cons a u =>
      simp only [exactWords, List.mem_flatMap, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨s, hs, w, hw, rfl, rfl⟩
        obtain ⟨hl, ht⟩ := (ih w).1 hw
        exact ⟨by omega, fun x hx => hx.elim (fun h => h.symm ▸ hs) (ht x)⟩
      · rintro ⟨hl, h⟩
        exact ⟨a, h a (Or.inl rfl), u, (ih u).2 ⟨by omega, fun x hx => h x (Or.inr hx)⟩, rfl, rfl⟩

def boundedWords {L : Type} (letters : List L) (n : ℕ) : List (List L) :=
  (List.range (n + 1)).flatMap (exactWords letters)

theorem mem_boundedWords {L : Type} (letters : List L) (n : ℕ) (u : List L) :
    u ∈ boundedWords letters n ↔ u.length ≤ n ∧ ∀ s ∈ u, s ∈ letters := by
  simp only [boundedWords, List.mem_flatMap, List.mem_range, mem_exactWords]
  constructor
  · rintro ⟨m, hm, rfl, h⟩
    exact ⟨Nat.lt_succ_iff.mp hm, h⟩
  · rintro ⟨hm, h⟩
    exact ⟨u.length, Nat.lt_succ_iff.mpr hm, rfl, h⟩

def trueIdentities (n bound : ℕ) : List (Word (MatrixMachineWitness.Letter n)) :=
  (boundedWords (Encodable.sortedUniv (MatrixMachineWitness.Letter n × Bool)) bound).filter
    (trueWord n)

theorem mem_trueIdentities (n bound : ℕ) (u : Word (MatrixMachineWitness.Letter n)) :
    u ∈ trueIdentities n bound ↔
      u.length ≤ bound ∧ value (letterValue n (FreeAlgebra.ι (ZMod 2))) u = 1 := by
  simp [trueIdentities, mem_boundedWords, trueWord_iff]

def boundedIdentity (n bound : ℕ) (i : Fin (trueIdentities n bound).length) :
    Word (MatrixMachineWitness.Letter n) := (trueIdentities n bound).get i

theorem boundedIdentity_true (n bound : ℕ) (i : Fin (trueIdentities n bound).length) :
    value (letterValue n (FreeAlgebra.ι (ZMod 2))) (boundedIdentity n bound i) = 1 :=
  ((mem_trueIdentities n bound _).mp (List.get_mem _ _)).2

end Papers.LowTotalDegree.BCSHalting.ExecutableTrueIdentities
