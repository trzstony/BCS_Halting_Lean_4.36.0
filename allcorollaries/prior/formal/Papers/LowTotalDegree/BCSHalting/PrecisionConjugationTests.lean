module

public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalWords
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSubgroups
import Mathlib.Tactic

/-! Conjugates of the H-generators by the selected top-diagonal words are
named in the H-alphabet, using the actual semidirect block calculation. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionConjugationTests

open Matrix MatrixMachineWitness MatrixGroupGeneration MatrixMachineSubgroups
open MatrixBlockDecomposition MatrixBlockSubgroups MatrixBlockTransport
open MatrixSOSKazhdanInputs MatrixRationalSOSSearch PrecisionCanonicalWords
open HaltingGroupWitness (Word value value_cons value_nil value_append wordInverse
  value_wordInverse)

private theorem leftDiag_conj {I J K A : Type} [Ring A]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (U : (Matrix I I A)ˣ) (L : (Matrix J J A)ˣ) (v : Matrix J K A)
    (B : Matrix I J A) (c : Matrix I K A) :
    leftDiag (J ⊕ K) U * hBlock L v B c * (leftDiag (J ⊕ K) U)⁻¹ =
      hBlock L v (U.val * B) (U.val * c) := by
  rw [← map_inv]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hBlock_val, hBlock_val]
  change fromBlocks U.val 0 0 1 * fromBlocks 1 (cols B c) 0 _ *
    fromBlocks U⁻¹.val 0 0 1 = _
  have hU : U.val * U⁻¹.val = 1 := Units.val_mul U U⁻¹ ▸ congrArg Units.val (mul_inv_cancel U)
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.one_mul,
    hU]
  congr 1
  ext i j
  cases j <;> rfl

theorem p_conjugates_h (n : ℕ) {g h : G n} (hg : g ∈ pGenerated n) (hh : h ∈ hGenerated n) :
    g * h * g⁻¹ ∈ hGenerated n := by
  rw [pGenerated_eq] at hg
  rw [hGenerated_eq] at hh ⊢
  obtain ⟨U, _, rfl⟩ := hg
  obtain ⟨v, hv, rfl⟩ := hh
  obtain ⟨L, hL, b, B, c, rfl⟩ := (mem_hSubgroup _ _).mp hv
  rw [topEmbed, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, leftDiag_conj]
  exact ⟨_, (mem_hSubgroup _ _).mpr ⟨L, hL, b, U.val * B, U.val * c, rfl⟩, rfl⟩

def target (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) : Word (Letter n) :=
  let g' := relabel (pLabel n) g
  g' ++ [(hLabel n s, false)] ++ wordInverse g'

theorem target_h_mem (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) :
    actual n (target n g s) ∈ hGenerated n := by
  rw [actual, target, value_append, value_append, value_wordInverse, value_relabel]
  apply p_conjugates_h
  · exact value_mem_closure (pValue n) g
  · rw [value_cons, value_nil, ite_eq_right (by decide), mul_one]
    exact Subgroup.subset_closure ⟨s, rfl⟩

theorem target_representable (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) :
    ∃ w, actual n (relabel (hLabel n) w) = actual n (target n g s) := by
  obtain ⟨w, hw⟩ := denote_surjective n (hLabel n)
    ⟨actual n (target n g s), target_h_mem n g s⟩
  refine ⟨w, ?_⟩
  simpa only [actual, value_relabel, denote] using congrArg Subtype.val hw

def conjugateWord (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) : Word (HLetter n) :=
  name n (hLabel n) (target n g s) (target_representable n g s)

theorem conjugateWord_exact (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) :
    actual n (relabel (hLabel n) (conjugateWord n g s)) = actual n (target n g s) :=
  name_spec n (hLabel n) (target n g s) (target_representable n g s)

def conjugationTest (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) : Word (Letter n) :=
  target n g s ++ wordInverse (relabel (hLabel n) (conjugateWord n g s))

def conjugationTests (n : ℕ) (L : List (Word (PLetter n))) : List (Word (Letter n)) :=
  L.flatMap fun g => (Encodable.sortedUniv (HLetter n)).map (conjugationTest n g)

theorem conjugationTest_true (n : ℕ) (g : Word (PLetter n)) (s : HLetter n) :
    actual n (conjugationTest n g s) = 1 := by
  have h := conjugateWord_exact n g s
  unfold actual at h ⊢
  rw [conjugationTest, value_append, value_wordInverse, h, mul_inv_cancel]

theorem conjugationTests_true (n : ℕ) (L : List (Word (PLetter n))) :
    ∀ r ∈ conjugationTests n L, actual n r = 1 := by
  intro r hr
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
  exact conjugationTest_true n g s

end Papers.LowTotalDegree.BCSHalting.PrecisionConjugationTests
