module

public import Papers.LowTotalDegree.BCSHalting.MatrixSOSComputable
public import Papers.LowTotalDegree.BCSHalting.EffectiveCommutatorSOS
import Mathlib.Tactic

/-! Compile every coefficient-identification pair into a true relator and
compute the exact rational error budget from an integer coefficient bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixSOSRelatorTests

open GaussianRationalGroupAlgebra RationalSOSWordChecker MatrixRationalSOSSearch
open HaltingGroupWitness (Word wordInverse)
open scoped BigOperators

variable {I : Type}

def difference (p : Poly (Word I)) (c : Certificate (Word I)) : Poly (Word I) :=
  expand List.append wordInverse c ++ polynomialNeg p

theorem difference_zero (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (p : Poly (Word I)) (c : Certificate (Word I))
    (h : accepts (eqWord n label) List.append wordInverse p c = true) :
    interpret (denote n label) (difference p c) = 0 := by
  rw [accepts, Bool.and_eq_true] at h
  exact (polynomialZero_spec _ _ (eqWord_spec n label) _).mp h.2

def pairs (eq : Word I → Word I → Bool) (p : Poly (Word I)) : List (Word I × Word I) :=
  p.flatMap fun a => (p.filter fun b => eq a.1 b.1).map fun b => (a.1, b.1)

theorem mem_pairs (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (p : Poly (Word I)) (u v : Word I) :
    (u, v) ∈ pairs (eqWord n label) p ↔
      u ∈ p.map Prod.fst ∧ v ∈ p.map Prod.fst ∧ denote n label u = denote n label v := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, eqWord_spec]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, he⟩, rfl, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, he⟩
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, he⟩
    exact ⟨a, ha, b, ⟨hb, he⟩, rfl, rfl⟩

def tests (eq : Word I → Word I → Bool) (p : Poly (Word I)) : List (Word I) :=
  (pairs eq p).map fun a => a.1 ++ wordInverse a.2

theorem tests_true (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (p : Poly (Word I)) {w : Word I} (hw : w ∈ tests (eqWord n label) p) :
    denote n label w = 1 := by
  obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp hw
  have he := ((mem_pairs n label p u v).mp hp).2.2
  rw [denote_append, denote_inverse, he, mul_inv_cancel]

theorem tests_complete (n : ℕ) (label : I → MatrixMachineWitness.Letter n)
    (p : Poly (Word I)) {u v : Word I}
    (hu : u ∈ p.map Prod.fst) (hv : v ∈ p.map Prod.fst) (he : denote n label u = denote n label v) :
    u ++ wordInverse v ∈ tests (eqWord n label) p :=
  List.mem_map.mpr ⟨(u, v), (mem_pairs n label p u v).mpr ⟨hu, hv, he⟩, rfl⟩

def mass (c : PrimitiveGaussianCodes.Code) : ℕ :=
  c.1.1 + c.1.2.1 + (c.2.1 + c.2.2.1)

def massBound (p : Poly (Word I)) : ℕ := (p.map fun q => mass q.2).sum

open PrimitiveGaussianCodes (ratValue denominator) in
private theorem abs_ratValue (c : PrimitiveGaussianCodes.RatCode) :
    |(ratValue c : ℝ)| ≤ (c.1 + c.2.1 : ℕ) := by
  have hd : (1 : ℝ) ≤ denominator c := by
    unfold denominator
    exact_mod_cast (Nat.succ_pos c.2.2)
  simp only [ratValue, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, abs_div,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hd), Nat.cast_add]
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)]
  have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ (c.1 : ℝ) + c.2.1 by positivity)
  rw [mul_one] at hu
  exact (abs_sub _ _).trans ((by simp : |(c.1 : ℝ)| + |(c.2.1 : ℝ)| =
    (c.1 : ℝ) + c.2.1).le.trans hu)

theorem mass_upper (c : PrimitiveGaussianCodes.Code) :
    ‖embed (PrimitiveGaussianCodes.value c)‖ ≤ (mass c : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [embed_re, embed_im, PrimitiveGaussianCodes.value, mass, Nat.cast_add]
  exact add_le_add (by simpa only [Nat.cast_add] using abs_ratValue c.1)
    (by simpa only [Nat.cast_add] using abs_ratValue c.2)

theorem massBound_upper (p : Poly (Word I)) :
    (∑ j : Fin p.length, ‖embed (PrimitiveGaussianCodes.value (p.get j).2)‖) ≤
      (massBound p : ℝ) := by
  have hM : (∑ j : Fin p.length, (mass (p.get j).2 : ℝ)) ≤ (massBound p : ℝ) := by
    simp only [massBound, ← List.sum_ofFn, List.get_eq_getElem]
    rw [List.ofFn_getElem_eq_map p (fun q => (mass q.2 : ℝ))]
    norm_cast
    rw [List.map_map]
    rfl
  exact (Finset.sum_le_sum fun j _ => mass_upper (p.get j).2).trans hM

/-- The raw code for exactly the existing rational certificate tolerance. -/
def toleranceCode (β : PrimitiveGaussianCodes.RatCode) (p : Poly (Word I)) :
    PrimitiveGaussianCodes.RatCode :=
  PrimitiveGaussianCodes.mulCode β (1, 0, 4 * (massBound p + 1) - 1)

theorem toleranceCode_spec (β : PrimitiveGaussianCodes.RatCode) (p : Poly (Word I)) :
    PrimitiveGaussianCodes.ratValue (toleranceCode β p) =
      EffectiveCommutatorSOS.rationalTolerance
        (PrimitiveGaussianCodes.ratValue β) (massBound p) := by
  have h : 1 ≤ 4 * (massBound p + 1) := by omega
  rw [toleranceCode, PrimitiveGaussianCodes.ratValue_mul]
  simp [PrimitiveGaussianCodes.ratValue, PrimitiveGaussianCodes.denominator,
    Nat.sub_add_cancel h, EffectiveCommutatorSOS.rationalTolerance, div_eq_mul_inv]

end Papers.LowTotalDegree.BCSHalting.MatrixSOSRelatorTests
