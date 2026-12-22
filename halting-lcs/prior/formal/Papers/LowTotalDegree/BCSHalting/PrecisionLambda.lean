module

public import Papers.LowTotalDegree.BCSHalting.PrecisionTransvectionLists
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic

/-! Enumerate the entire binary special linear group in the top block.
Each matrix is named by executable word search, which terminates because
over F₂ the only invertible diagonal is the identity. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionLambda

open Matrix MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open FiniteMatrixSpecialization ExecutableTrueIdentities
open HaltingGroupWitness (Word value value_nil value_cons value_append)
open scoped BigOperators

abbrev Bin (n : ℕ) := Matrix (Fin (n + 3)) (Fin (n + 3)) (ZMod 2)

def binLetter (n : ℕ) (s : OffDiagonal (n + 3)) : (Bin n)ˣ :=
  transvectionUnit s.val.1 s.val.2 s.property 1

private theorem binary_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : c.val = 0 ∨ c.val = 1 := by have := ZMod.val_lt c; omega
  rcases h with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm))

theorem binary_representable (n : ℕ) (M : Bin n) (hM : M.det = 1) :
    ∃ w : Word (OffDiagonal (n + 3)), (value (binLetter n) w).val = M := by
  generalize h : M.det = d at hM
  have hd : d = 1 := hM
  clear hM
  refine Matrix.diagonal_transvection_induction
    (P := fun D : Bin n => ∃ w : Word (OffDiagonal (n + 3)), (value (binLetter n) w).val = D)
    M ?_ ?_ ?_
  · intro D hdet
    have hprod : ∏ i, D i = 1 := by rw [← det_diagonal, hdet, h, hd]
    have hD : D = 1 := by
      funext i
      have hn : D i ≠ 0 := by
        intro hi
        have hz := Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [hprod] at hz
        exact one_ne_zero hz
      exact (binary_cases (D i)).resolve_left hn
    exact ⟨[], by simp [hD]⟩
  · intro t
    rcases t with ⟨i, j, hij, c⟩
    rcases binary_cases c with h0 | h1
    · subst c
      exact ⟨[], by simp [Matrix.transvection]⟩
    · subst c
      exact ⟨[(⟨(i, j), hij⟩, false)], by
        simp [binLetter, transvectionUnit, Matrix.transvection]⟩
  · rintro D E ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u ++ v, by rw [value_append, Units.val_mul, hu, hv]⟩

def atLength (n : ℕ) (M : Bin n) (length : ℕ) : Option (Word (OffDiagonal (n + 3))) :=
  (exactWords (Encodable.sortedUniv (OffDiagonal (n + 3) × Bool)) length).find? fun w =>
    decide ((value (binLetter n) w).val = M)

theorem atLength_exists (n : ℕ) (M : Bin n) (hM : M.det = 1) :
    ∃ length, (atLength n M length).isSome := by
  obtain ⟨w, hw⟩ := binary_representable n M hM
  refine ⟨w.length, List.find?_isSome.mpr ⟨w, ?_, by simpa using hw⟩⟩
  simp [mem_exactWords]

def binaryName (n : ℕ) (M : Bin n) (hM : M.det = 1) : Word (OffDiagonal (n + 3)) :=
  (atLength n M (Nat.find (atLength_exists n M hM))).getD []

theorem binaryName_exact (n : ℕ) (M : Bin n) (hM : M.det = 1) :
    (value (binLetter n) (binaryName n M hM)).val = M := by
  have hs := Nat.find_spec (atLength_exists n M hM)
  unfold binaryName
  cases he : atLength n M (Nat.find (atLength_exists n M hM)) with
  | none => simp [he] at hs
  | some w =>
    change (value (binLetter n) w).val = M
    unfold atLength at he
    have hb : (fun u : Word (OffDiagonal (n + 3)) =>
      decide ((value (binLetter n) u).val = M)) w = true :=
      List.find?_some (p := fun u : Word (OffDiagonal (n + 3)) =>
        decide ((value (binLetter n) u).val = M)) he
    exact of_decide_eq_true hb

def liftBinaryWord {n : ℕ} (w : Word (OffDiagonal (n + 3))) : Word (PLetter n) :=
  w.map fun s => ((s.1, 0), s.2)

def liftBinary (n : ℕ) : (Bin n)ˣ →* G n :=
  (topEmbed n).comp (specialize (algebraMap (ZMod 2) A))

theorem liftBinaryWord_value (n : ℕ) (w : Word (OffDiagonal (n + 3))) :
    value (pValue n) (liftBinaryWord w) = liftBinary n (value (binLetter n) w) := by
  induction w with
  | nil => rw [liftBinaryWord, List.map_nil, value_nil, value_nil, map_one]
  | cons a w ih =>
    rcases a with ⟨s, b⟩
    have hs : pValue n (s, 0) = liftBinary n (binLetter n s) := by
      rw [liftBinary, MonoidHom.comp_apply, binLetter, specialize_transvection, map_one,
        topEmbed_single]
      rfl
    cases b <;> simp [liftBinaryWord, ← ih, ← hs]

instance binEncodable (n : ℕ) : Encodable (Bin n) :=
  letI : Primcodable (ZMod 2) := inferInstanceAs (Primcodable (Fin 2))
  inferInstanceAs (Encodable (Fin (n + 3) → Fin (n + 3) → ZMod 2))

def binarySL (n : ℕ) : List {M : Bin n // M.det = 1} :=
  (Encodable.sortedUniv (Bin n)).filterMap fun M =>
    if h : M.det = 1 then some ⟨M, h⟩ else none

theorem mem_binarySL (n : ℕ) (M : {M : Bin n // M.det = 1}) : M ∈ binarySL n := by
  refine List.mem_filterMap.mpr ⟨M.val, by simp, ?_⟩
  rw [dite_eq_left M.property]

def lambdaWords (n : ℕ) : List (Word (PLetter n)) :=
  (binarySL n).map fun M => liftBinaryWord (binaryName n M.val M.property)

theorem lambdaWords_exact (n : ℕ) (g : G n) :
    (∃ w ∈ lambdaWords n, value (pValue n) w = g) ↔
      ∃ U : (Bin n)ˣ, U.val.det = 1 ∧ liftBinary n U = g := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨M, _, rfl⟩ := List.mem_map.mp hw
    refine ⟨value (binLetter n) (binaryName n M.val M.property), ?_, ?_⟩
    · rw [binaryName_exact]; exact M.property
    · rw [liftBinaryWord_value]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨liftBinaryWord (binaryName n U.val hU),
      List.mem_map.mpr ⟨⟨U.val, hU⟩, mem_binarySL n _, rfl⟩, ?_⟩
    rw [liftBinaryWord_value, Units.ext (binaryName_exact n U.val hU)]

end Papers.LowTotalDegree.BCSHalting.PrecisionLambda
