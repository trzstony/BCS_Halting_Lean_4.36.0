module

public import Papers.LowTotalDegree.BCSHalting.ALTStackedFamily
public import Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
import Mathlib.Tactic

/-! On the genuine direct sum of the chosen ranges, coordinate projections
are orthogonal and reduce the dependent block-diagonal unitaries. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStackedPartition

open Matrix ALTPartitionStretch
open scoped MatrixOrder ComplexOrder

variable {j : Type} [Fintype j] [DecidableEq j] {r : j → ℕ}

local notation "I" => (Σ i, Fin (r i))
local notation "K" => Matrix I I ℂ

def slot (i : j) : K := Matrix.diagonal fun x => if x.1 = i then 1 else 0

theorem slot_partition : Partition (slot (r := r)) := by
  classical
  constructor
  · intro i
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hi : x.1 = i <;> simp [slot, hi]
    · simp [slot, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hxy, Ne.symm hxy]
  · intro i
    rw [slot, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases h : x.1 = i <;> simp [h]
  · intro i l hil
    rw [slot, slot, Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hi : x.1 = i
      · simp [hi, hil]
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne, hxy]
  · ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst y
      simp [slot]
    · simp [slot, Matrix.diagonal_apply_ne, hxy, Matrix.one_apply_ne]

theorem slot_commutes (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (i : j) :
    slot i * Matrix.blockDiagonal' B = Matrix.blockDiagonal' B * slot i := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [slot, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : x = y
  · subst y
    simp [mul_comm]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, mul_zero, zero_mul]

def blockUnitary (V : ∀ i, unitary (Matrix (Fin (r i)) (Fin (r i)) ℂ)) : unitary K := by
  refine ⟨Matrix.blockDiagonal' (fun i => V i), Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (Matrix.blockDiagonal' (fun i => (V i : Matrix (Fin (r i)) (Fin (r i)) ℂ)))ᴴ *
    Matrix.blockDiagonal' (fun i => (V i : Matrix (Fin (r i)) (Fin (r i)) ℂ)) = 1
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have h (i : j) : (V i : Matrix (Fin (r i)) (Fin (r i)) ℂ)ᴴ * V i = 1 :=
    Unitary.coe_star_mul_self (V i)
  simp only [h]
  change Matrix.blockDiagonal' (1 : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) = 1
  exact Matrix.blockDiagonal'_one

def selector (i : j) : Matrix (Fin (r i)) I ℂ :=
  fun x y => if (⟨i, x⟩ : I) = y then 1 else 0

omit [Fintype j] in
theorem selector_entry (i : j) (x : Fin (r i)) (y : I) :
    selector i x y = if (⟨i, x⟩ : I) = y then 1 else 0 := rfl

omit [Fintype j] in
theorem selector_star_mul (i : j) : (selector (r := r) i)ᴴ * selector i = slot i := by
  ext x y
  have hExp :
      (((selector (r := r) i)ᴴ * selector (r := r) i) : K) x y =
        ∑ z : Fin (r i), if (⟨i, z⟩ : I) = x ∧ (⟨i, z⟩ : I) = y then (1 : ℂ)
        else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, selector_entry]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h1 : (⟨i, z⟩ : I) = x <;> by_cases h2 : (⟨i, z⟩ : I) = y <;> simp [h1, h2]
  rw [hExp]
  by_cases hxy : x = y
  · subst y
    rcases x with ⟨x, a⟩
    simp only [and_self, slot, Matrix.diagonal_apply_eq]
    by_cases hxi : x = i
    · subst x
      simp
    · have hz (z : Fin (r i)) : (⟨i, z⟩ : I) ≠ ⟨x, a⟩ :=
        fun e => hxi (congrArg Sigma.fst e).symm
      simp [hxi, hz]
  · have hz (z : Fin (r i)) : ¬ ((⟨i, z⟩ : I) = x ∧ (⟨i, z⟩ : I) = y) :=
      fun e => hxy (e.1.symm.trans e.2)
    simp [hz, slot, Matrix.diagonal_apply_ne, hxy]

theorem selector_mul_star (i : j) :
    selector (r := r) i * (selector (r := r) i)ᴴ = (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ) := by
  ext x y
  rw [Matrix.mul_apply]
  have he (z : I) :
      selector i x z * ((selector i)ᴴ) z y =
        if z = (⟨i, x⟩ : I) then (if x = y then (1 : ℂ) else 0) else 0 := by
    simp only [selector_entry, Matrix.conjTranspose_apply]
    by_cases hz : z = (⟨i, x⟩ : I)
    · subst z
      by_cases hxy : x = y <;> simp [hxy, eq_comm]
    · have hz' : (⟨i, x⟩ : I) ≠ z := Ne.symm hz
      simp [hz, hz']
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]

variable {n : Type} [Fintype n]

omit [Fintype n] in
theorem selector_row (i : j) (Y : Matrix I n ℂ) :
    selector i * Y = Matrix.of (fun a b => Y ⟨i, a⟩ b) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, a⟩ : I)]
  · simp [selector]
  · intro x _ hx
    simp [selector, Ne.symm hx]
  · simp

theorem selector_block (i : j) (V : ∀ j, unitary (Matrix (Fin (r j)) (Fin (r j)) ℂ)) :
    selector i * (blockUnitary V : K) =
      (V i : Matrix (Fin (r i)) (Fin (r i)) ℂ) * selector i := by
  rw [selector_row]
  ext a ⟨l, b⟩
  rw [Matrix.mul_apply]
  change Matrix.blockDiagonal' (fun j => (V j : Matrix (Fin (r j)) (Fin (r j)) ℂ))
      ⟨i, a⟩ ⟨l, b⟩ = _
  by_cases h : i = l
  · subst l
    rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single b]
    · simp [selector]
    · intro x _ hx
      simp [selector, hx]
    · simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have h' : (⟨i, x⟩ : I) ≠ ⟨l, b⟩ := fun e => h (congrArg Sigma.fst e)
    simp [selector, h']

omit [Fintype n] in
theorem selector_stack (i : j) (W : ∀ i, Matrix n (Fin (r i)) ℂ) :
    selector i * (ALTStackedFamily.columnStack W)ᴴ = (W i)ᴴ := by
  rw [selector_row]
  ext a b
  rfl


end Papers.LowTotalDegree.BCSHalting.ALTStackedPartition
