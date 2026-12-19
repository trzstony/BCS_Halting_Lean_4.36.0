module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSampler
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! The combinatorial generator closure in the bounded-length CVY base
presentation. Prefixes are taken in increasing order of the standard basis;
zero prefixes and duplicate vectors are not generators. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVYBase

open Finset
open scoped BigOperators

abbrev Binary (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ}

def standard (i : Fin k) : Binary k := Pi.single i 1

@[simp]
theorem standard_apply_same (i : Fin k) : standard i i = 1 :=
  Pi.single_eq_same i 1

theorem standard_apply_other {i j : Fin k} (h : j ≠ i) : standard i j = 0 :=
  Pi.single_eq_of_ne h _

theorem standard_ne_zero (i : Fin k) : standard i ≠ 0 := by
  intro h
  have hh := congrFun h i
  rw [standard_apply_same] at hh
  exact one_ne_zero hh

def support (v : Binary k) : Finset (Fin k) := univ.filter fun i => v i ≠ 0

def weight (v : Binary k) : ℕ := (support v).card

theorem mem_support {v : Binary k} {i : Fin k} : i ∈ support v ↔ v i ≠ 0 := by
  simp [support]

theorem bit_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | exact (ha rfl).elim | rfl

theorem bit_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem standard_weight (i : Fin k) : weight (standard i) = 1 := by
  have h : support (standard i) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [mem_support]
    · simp [mem_support, hj, standard_apply_other hj]
  rw [weight, h, card_singleton]

theorem weight_pos_iff {v : Binary k} : 0 < weight v ↔ v ≠ 0 := by
  constructor
  · rintro h rfl
    simp [weight, support] at h
  · intro h
    obtain ⟨i, hi⟩ : ∃ i : Fin k, v i ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    exact card_pos.mpr ⟨i, mem_support.mpr hi⟩

/-- The prefixVector consisting exactly of coordinates before the cutoff. -/
def prefixVector (v : Binary k) (r : ℕ) : Binary k := fun i =>
  if i.val < r then v i else 0

@[simp]
theorem prefix_zero (v : Binary k) : prefixVector v 0 = 0 := by
  funext i
  simp [prefixVector]

@[simp]
theorem prefix_full (v : Binary k) : prefixVector v k = v := by
  funext i
  simp [prefixVector, i.isLt]

/-- A cutoff need not sample a relation when the new coordinate is zero. -/
theorem prefix_step (v : Binary k) (i : Fin k) :
    prefixVector v (i.val + 1) = prefixVector v i.val + v i • standard i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [prefixVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have hh : j.val < i.val + 1 ↔ j.val < i.val := by
      have hne : j.val ≠ i.val := fun he => h (Fin.ext he)
      omega
    simp [prefixVector, hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul, standard_apply_other h]

theorem prefix_step_nonzero (v : Binary k) (i : Fin k) (hi : i ∈ support v) :
    prefixVector v (i.val + 1) = prefixVector v i.val + standard i := by
  rw [prefix_step, bit_eq_one_of_ne_zero (mem_support.mp hi), one_smul]

/-- Adding a supported basis vector removes exactly that coordinate. -/
theorem support_split (v : Binary k) (i : Fin k) (hi : i ∈ support v) :
    support (v + standard i) = (support v).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_support, Pi.add_apply, bit_eq_one_of_ne_zero (mem_support.mp hi),
      show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [mem_support, Pi.add_apply, standard_apply_other h, h]

theorem weight_split (v : Binary k) (i : Fin k) (hi : i ∈ support v) :
    weight (v + standard i) = weight v - 1 := by
  rw [weight, support_split _ _ hi, card_erase_of_mem hi, weight]

/-- All nonzero prefixes of the initial vectors. Repeated cutoffs give
the same set as retaining only successive nonzero additions. -/
def prefixSet (initial : Finset (Binary k)) : Finset (Binary k) :=
  (initial.biUnion fun v =>
    (univ : Finset (Fin (k + 1))).image fun r => prefixVector v r.val).erase 0

def lowWeight (J : ℕ) : Finset (Binary k) :=
  univ.filter fun v => 1 ≤ weight v ∧ weight v ≤ J

/-- The actual enlarged set S of distinct nonzero generators. -/
def baseGenerators (initial : Finset (Binary k)) (J : ℕ) : Finset (Binary k) :=
  prefixSet initial ∪ lowWeight J

theorem prefix_mem {initial : Finset (Binary k)} {v : Binary k} (hv : v ∈ initial)
    {r : ℕ} (hr : r ≤ k) (hn : prefixVector v r ≠ 0) : prefixVector v r ∈ prefixSet initial := by
  refine mem_erase.mpr ⟨hn, mem_biUnion.mpr ⟨v, hv, ?_⟩⟩
  exact mem_image.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩, mem_univ _, rfl⟩

theorem initial_mem {initial : Finset (Binary k)} {v : Binary k} (hv : v ∈ initial)
    (hn : v ≠ 0) : v ∈ prefixSet initial := by
  simpa only [prefix_full] using prefix_mem hv (le_rfl : k ≤ k)
    (show prefixVector v k ≠ 0 by simpa only [prefix_full])

theorem zero_not_mem_base (initial : Finset (Binary k)) (J : ℕ) :
    (0 : Binary k) ∉ baseGenerators initial J := by
  simp [baseGenerators, prefixSet, lowWeight, weight, support]

theorem standard_mem_base (initial : Finset (Binary k)) {J : ℕ} (hJ : 1 ≤ J) (i : Fin k) :
    standard i ∈ baseGenerators initial J := by
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [standard_weight]
  exact ⟨le_rfl, hJ⟩

theorem split_mem_base {initial : Finset (Binary k)} {v : Binary k} {J : ℕ}
    (hv₀ : 2 ≤ weight v) (hv₁ : weight v ≤ J) {i : Fin k} (hi : i ∈ support v) :
    v + standard i ∈ baseGenerators initial J := by
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [weight_split _ _ hi]
  omega

end Papers.LowTotalDegree.BCSHalting.CVYBase
