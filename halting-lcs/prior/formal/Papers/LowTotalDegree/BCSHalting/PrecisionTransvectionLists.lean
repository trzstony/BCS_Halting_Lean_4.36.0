module

public import Papers.LowTotalDegree.BCSHalting.PrecisionGateLists
public import Papers.LowTotalDegree.BCSHalting.PrecisionCanonicalWords
import Mathlib.Tactic

/-! Short products of transvections at gate values, and the complete
multiplication table among the selected, canonically named words. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionTransvectionLists

open MatrixMachineWitness MatrixGroupGeneration MatrixRationalSOSSearch
open MatrixSOSKazhdanInputs PrecisionCanonicalWords PrecisionGateLists
open ExecutableTrueIdentities FiniteMatrixSpecialization
open HaltingGroupWitness (Word value value_append wordInverse value_wordInverse)

def third {n : ℕ} (i j : Fin (n + 3)) : Fin (n + 3) :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

theorem third_ne_left {n : ℕ} {i j : Fin (n + 3)} (h : i ≠ j) : third i j ≠ i := by
  have h20 : (2 : Fin (n + 3)) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change 2 % (n + 3) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h21 : (2 : Fin (n + 3)) ≠ 1 := by
    intro he
    have hv := congrArg Fin.val he
    change 2 % (n + 3) = 1 % (n + 3) at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  unfold third
  split <;> rename_i h₀
  · exact h₀.1.symm
  · split <;> rename_i h₁
    · exact h₁.1.symm
    · simp only [not_and_or, not_not] at h₀ h₁
      rcases h₀ with rfl | rfl <;> rcases h₁ with h' | h' <;> simp_all

theorem third_ne_right {n : ℕ} {i j : Fin (n + 3)} (h : i ≠ j) : third i j ≠ j := by
  have he : third i j = third j i := by simp [third, and_comm]
  rw [he]
  exact third_ne_left h.symm

def elementaryWord (n : ℕ) (ij : OffDiagonal (n + 3)) (a : P) : Word (PLetter n) :=
  pTriangleWord n (triangle ij.val.1 ij.val.2 (third ij.val.1 ij.val.2) ij.property
    (third_ne_left ij.property).symm (third_ne_right ij.property).symm)
    (polynomialExpr a) 0 1 (by decide)

theorem elementaryWord_value (n : ℕ) (ij : OffDiagonal (n + 3)) (a : P) :
    value (pValue n) (elementaryWord n ij a) =
      transvectionUnit (top n ij.val.1) (top n ij.val.2)
        ((top n).injective.ne ij.property) (algebraEquiv.symm (ExecutableFreePolynomial.value a)) :=
  (value_pTriangleWord n _ _ 0 1 (by decide)).trans (by rw [polynomialExpr_exact]; rfl)

def elementaryWords (n : ℕ) (B : List P) : List (Word (PLetter n)) :=
  (Encodable.sortedUniv (OffDiagonal (n + 3))).flatMap fun ij => B.map (elementaryWord n ij)

theorem elementaryWords_spec (n : ℕ) (B : List P) (w : Word (PLetter n)) :
    w ∈ elementaryWords n B ↔ ∃ ij : OffDiagonal (n + 3), ∃ a ∈ B, elementaryWord n ij a = w := by
  simp [elementaryWords]

def products (n k : ℕ) (B : List P) : List (Word (PLetter n)) :=
  (boundedWords (elementaryWords n B) k).map List.flatten

theorem products_spec (n k : ℕ) (B : List P) (w : Word (PLetter n)) :
    w ∈ products n k B ↔ ∃ l : List (Word (PLetter n)),
      l.length ≤ k ∧ (∀ v ∈ l, v ∈ elementaryWords n B) ∧ l.flatten = w := by
  simp only [products, List.mem_map, mem_boundedWords]
  tauto

def generators (n : ℕ) : List (Word (PLetter n)) :=
  (Encodable.sortedUniv (PLetter n)).map fun s => [(s, false)]

def canonicalP (n : ℕ) (w : Word (PLetter n)) : Word (PLetter n) :=
  name n (pLabel n) (relabel (pLabel n) w) ⟨w, rfl⟩

theorem canonicalP_spec (n : ℕ) (w : Word (PLetter n)) :
    denote n (pLabel n) (canonicalP n w) = denote n (pLabel n) w := by
  apply Subtype.ext
  simpa only [actual, value_relabel, canonicalP, denote] using
    name_spec n (pLabel n) (relabel (pLabel n) w) ⟨w, rfl⟩

def selected (n k : ℕ) (B : List P) (lambda : List (Word (PLetter n))) : List (Word (PLetter n)) :=
  let base := products n k B ++ lambda ++ generators n
  (base ++ base.map wordInverse).map (canonicalP n)

theorem selected_products (n k : ℕ) (B : List P) (lambda : List (Word (PLetter n)))
    {w : Word (PLetter n)} (h : w ∈ products n k B) :
    canonicalP n w ∈ selected n k B lambda := by
  exact List.mem_map.mpr ⟨w, List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)), rfl⟩

def multiplicationTriples (n : ℕ) (L : List (Word (PLetter n))) :
    List (Word (PLetter n) × Word (PLetter n) × Word (PLetter n)) :=
  L.flatMap fun u => L.flatMap fun v =>
    (L.filter fun w => eqWord n (pLabel n) (u ++ v) w).map fun w => (u, v, w)

theorem multiplicationTriples_spec (n : ℕ) (L : List (Word (PLetter n)))
    (u v w : Word (PLetter n)) :
    (u, v, w) ∈ multiplicationTriples n L ↔
      u ∈ L ∧ v ∈ L ∧ w ∈ L ∧
        denote n (pLabel n) u * denote n (pLabel n) v = denote n (pLabel n) w := by
  simp only [multiplicationTriples, List.mem_flatMap, List.mem_map, List.mem_filter, eqWord_spec,
    denote_append, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, ⟨hc, he⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, he⟩
  · rintro ⟨hu, hv, hw, he⟩
    exact ⟨u, hu, v, hv, w, ⟨hw, he⟩, rfl, rfl, rfl⟩

def multiplicationTests (n : ℕ) (L : List (Word (PLetter n))) : List (Word (Letter n)) :=
  (multiplicationTriples n L).map fun (u, v, w) =>
    relabel (pLabel n) (u ++ v ++ wordInverse w)

theorem multiplicationTests_true (n : ℕ) (L : List (Word (PLetter n))) :
    ∀ w ∈ multiplicationTests n L, actual n w = 1 := by
  intro t ht
  obtain ⟨⟨u, v, w⟩, hw, rfl⟩ := List.mem_map.mp ht
  have he := ((multiplicationTriples_spec n L u v w).mp hw).2.2.2
  have he' := congrArg Subtype.val he
  change value (letter n (pLabel n)) u * value (letter n (pLabel n)) v =
    value (letter n (pLabel n)) w at he'
  rw [actual, value_relabel, value_append, value_append, value_wordInverse, he', mul_inv_cancel]

end Papers.LowTotalDegree.BCSHalting.PrecisionTransvectionLists
