module

public import Papers.LowTotalDegree.BCSHalting.KassabovPacking
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Kassabov
set_option linter.style.whitespace false

open Finset Matrix

variable {R : Type*} [Ring R]

/-- The concrete upper shift sends coordinate j to j-1 when j is positive. -/
def up (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- The concrete lower shift is the reverse of the upper shift. -/
def down (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val + 1 = i.val then 1 else 0

theorem up_pow_apply (n k : ℕ) (i j : Fin n) :
    ((up n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · have h' : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, up]
    by_cases hj : 0 < j.val
    · let a : Fin n := ⟨j.val - 1, by omega⟩
      rw [Finset.sum_eq_single a]
      · have ha : a.val + 1 = j.val := by dsimp [a]; omega
        have he : (i.val + k = a.val) ↔ i.val + (k + 1) = j.val := by dsimp [a]; omega
        simp [ha, he]
      · intro b _ hb
        have hn : b.val + 1 ≠ j.val := by
          intro h; apply hb; apply Fin.ext; dsimp [a]; omega
        simp [hn]
      · simp
    · have hr : i.val + (k + 1) ≠ j.val := by omega
      rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro b _
      have h : b.val + 1 ≠ j.val := by omega
      simp [h]

theorem down_pow_apply (n k : ℕ) (i j : Fin n) :
    ((down n : Matrix (Fin n) (Fin n) R) ^ k) i j =
      if j.val + k = i.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · have h' : j.val ≠ i.val := fun h' => h (Fin.ext h'.symm)
      simp [h, h']
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, down]
    by_cases hi : 0 < i.val
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single a]
      · have ha : a.val + 1 = i.val := by dsimp [a]; omega
        have he : (j.val + k = a.val) ↔ j.val + (k + 1) = i.val := by dsimp [a]; omega
        simp [ha, he]
      · intro b _ hb
        have hn : b.val + 1 ≠ i.val := by
          intro h; apply hb; apply Fin.ext; dsimp [a]; omega
        simp [hn]
      · simp
    · have hr : j.val + (k + 1) ≠ i.val := by omega
      rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro b _
      have h : b.val + 1 ≠ i.val := by omega
      simp [h]

theorem up_nilpotent (n : ℕ) : (up n : Matrix (Fin n) (Fin n) R) ^ n = 0 := by
  ext i j
  rw [up_pow_apply, ite_eq_right (by omega), Matrix.zero_apply]

theorem down_nilpotent (n : ℕ) : (down n : Matrix (Fin n) (Fin n) R) ^ n = 0 := by
  ext i j
  rw [down_pow_apply, ite_eq_right (by omega), Matrix.zero_apply]

/-- Entry formula for a lower power times an upper power of the same degree. -/
theorem down_up_same_pow (n k : ℕ) (i j : Fin n) :
    ((down n ^ k) * (up n) ^ k : Matrix (Fin n) (Fin n) R) i j =
      if i = j ∧ k ≤ i.val then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [down_pow_apply, up_pow_apply]
  by_cases hi : k ≤ i.val
  · let a : Fin n := ⟨i.val-k, by omega⟩
    rw [Finset.sum_eq_single a]
    · have ha : a.val + k = i.val := by dsimp [a]; omega
      simp [ha, Fin.val_inj, hi]
    · intro b _ hb
      have hn : b.val + k ≠ i.val := by
        intro h; apply hb; apply Fin.ext; dsimp [a]; omega
      simp [hn]
    · simp
  · rw [ite_eq_right (fun h => hi h.2)]
    apply Finset.sum_eq_zero
    intro b _
    have h : b.val + k ≠ i.val := by omega
    simp [h]

theorem up_down_apply (n : ℕ) (i j : Fin n) :
    (up n * down n : Matrix (Fin n) (Fin n) R) i j =
      if i = j ∧ i.val + 1 < n then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [up, down]
  by_cases hi : i.val + 1 < n
  · let a : Fin n := ⟨i.val+1, hi⟩
    rw [Finset.sum_eq_single a]
    · simp [a, hi, Fin.val_inj, eq_comm]
    · intro b _ hb
      have hn : i.val + 1 ≠ b.val := by
        intro h; apply hb; apply Fin.ext; exact h.symm
      simp [hn]
    · simp
  · rw [ite_eq_right (fun h => hi h.2)]
    apply Finset.sum_eq_zero
    intro b _
    have h : i.val + 1 ≠ b.val := by omega
    simp [h]

theorem concrete_shift_relation (N : ℕ) :
    (up (N+1) : Matrix (Fin (N+1)) (Fin (N+1)) R) * down (N+1) +
      (down (N+1)) ^ N * (up (N+1)) ^ N = 1 := by
  ext i j
  rw [Matrix.add_apply, up_down_apply, down_up_same_pow, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : i.val < N
    · simp [hi, show ¬ N ≤ i.val by omega]
    · simp [hi, show N ≤ i.val by omega]
  · simp [h]

theorem concrete_corner (N : ℕ) :
    corner (up (N+1)) (down (N+1)) = (Matrix.single 0 0 1 :
      Matrix (Fin (N+1)) (Fin (N+1)) R) := by
  ext i j
  rw [corner, Matrix.sub_apply, Matrix.one_apply]
  have h := down_up_same_pow (R := R) (N+1) 1 i j
  simp only [pow_one] at h
  rw [h]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp
    · have hi' : 1 ≤ i.val := by
        have hh : i.val ≠ 0 := fun t => hi (Fin.ext t)
        omega
      simp [Matrix.single, Ne.symm hi, hi']
  · by_cases hi : i = 0
    · subst i
      simp [Matrix.single, hij]
    · simp [Matrix.single, hij, Ne.symm hi]

theorem concrete_column (N : ℕ) (i : Fin (N+1)) :
    entry (up (N+1)) (down (N+1)) i.val 0 = (Matrix.single i 0 1 :
      Matrix (Fin (N+1)) (Fin (N+1)) R) := by
  rw [entry, pow_zero, mul_one, concrete_corner]
  ext a b
  by_cases hb : b = 0
  · subst b
    rw [Matrix.mul_single_apply_same, mul_one, down_pow_apply]
    simp [Matrix.single, Fin.val_inj, eq_comm]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
    simp [Matrix.single, Ne.symm hb]

/-- A packed generator is literally the indicated entry of the first row,
placed in the first corner. Both row and column conventions are fixed. -/
theorem concrete_extracted (N : ℕ)
    (z : Matrix (Fin (N+1)) (Fin (N+1)) R) (i : Fin (N+1)) :
    extracted (up (N+1)) (down (N+1)) z i.val =
      Matrix.single 0 0 (z 0 i) := by
  rw [extracted, concrete_corner, concrete_column, Matrix.single_mul_mul_single, one_mul, mul_one]

noncomputable def firstRow {G : Type} [Fintype G] {N : ℕ}
    (idx : G → Fin (N+1)) (f : G → R) : Matrix (Fin (N+1)) (Fin (N+1)) R :=
  fun i j => if i = 0 then ∑ g, if idx g = j then f g else 0 else 0

theorem firstRow_at {G : Type} [Fintype G] {N : ℕ}
    (idx : G → Fin (N+1)) (hi : Function.Injective idx) (f : G → R) (g : G) :
    firstRow idx f 0 (idx g) = f g := by
  classical
  simp only [firstRow, ite_true]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    have hne : idx b ≠ idx g := fun h => hb (hi h)
    simp [hne]
  · simp

theorem firstRow_eval {G : Type} [Fintype G] (N : ℕ)
    (idx : G → Fin (N+1)) (hi : Function.Injective idx) (f : G → R) (r : RelatorExpr G) :
    evalWithUnit (corner (up (N+1)) (down (N+1)))
      (fun g => extracted (up (N+1)) (down (N+1)) (firstRow idx f) (idx g).val) r =
      Matrix.single 0 0 (RelatorExpr.eval f r) := by
  induction r with
  | one => exact concrete_corner N
  | var g => simp only [evalWithUnit, RelatorExpr.eval, concrete_extracted, firstRow_at idx hi]
  | add a b ha hb =>
    simp only [evalWithUnit, RelatorExpr.eval, ha, hb, Matrix.single_add]
  | sub a b ha hb =>
    simp only [evalWithUnit, RelatorExpr.eval, ha, hb]
    exact (map_sub (Matrix.singleAddMonoidHom (0 : Fin (N+1)) (0 : Fin (N+1)) :
      R →+ Matrix (Fin (N+1)) (Fin (N+1)) R) _ _).symm
  | mul a b ha hb =>
    simp only [evalWithUnit, RelatorExpr.eval, ha, hb, Matrix.single_mul_single_same]

/-- Packing in matrices gives the original first-row assignment.
In particular, vanishing source relators give a vanishing fourth equation. -/
theorem concrete_packed_eq_zero {G : Type} [Fintype G] (N : ℕ)
    (idx : G → Fin (N+1)) (hi : Function.Injective idx) (f : G → R)
    (r : Fin (N+1) → RelatorExpr G) (hr : ∀ j, RelatorExpr.eval f (r j) = 0) :
    packedSum (up (N+1)) (down (N+1))
      (fun j => evalWithUnit (corner (up (N+1)) (down (N+1)))
        (fun g => extracted (up (N+1)) (down (N+1)) (firstRow idx f) (idx g).val) (r j)) = 0 := by
  simp only [packedSum, firstRow_eval N idx hi, hr, Matrix.single_zero, mul_zero, sum_const_zero]

end Papers.LowTotalDegree.BCSHalting.Kassabov
