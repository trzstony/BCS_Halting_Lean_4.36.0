module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockDecomposition
import Mathlib.Tactic

/-! The counted factorization also describes actual subgroups: upper
parabolic matrices and the three-block group H with its middle diagonal
restricted to a specified subgroup. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockSubgroups

open Matrix MatrixBlockDecomposition

variable {I J K A : Type} [Ring A]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem parabolic_mul (D E : (Matrix J J A)ˣ) (B C : Matrix I J A) :
    parabolic D B * parabolic E C = parabolic (D * E) (C + B * E.val) := by
  apply Units.ext
  simp [parabolic_val, fromBlocks_multiply]

theorem parabolic_one : parabolic (1 : (Matrix J J A)ˣ) (0 : Matrix I J A) = 1 := by
  rw [parabolic, map_one, upperRight_zero, one_mul]

theorem parabolic_inv (D : (Matrix J J A)ˣ) (B : Matrix I J A) :
    (parabolic D B)⁻¹ = parabolic D⁻¹ (-(B * D.inv)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [parabolic_mul]
  change parabolic (D * D⁻¹) (-(B * D.inv) + B * D.inv) = 1
  rw [mul_inv_cancel, neg_add_cancel, parabolic_one]

def parabolicSubgroup (I : Type) [Fintype I] [DecidableEq I] (E : Subgroup (Matrix J J A)ˣ) :
    Subgroup (Matrix (I ⊕ J) (I ⊕ J) A)ˣ where
  carrier := {g | ∃ D ∈ E, ∃ B, g = parabolic D B}
  one_mem' := ⟨1, E.one_mem, 0, parabolic_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨D, hD, B, rfl⟩ ⟨F, hF, C, rfl⟩
    exact ⟨D * F, E.mul_mem hD hF, _, parabolic_mul D F B C⟩
  inv_mem' := by
    rintro _ ⟨D, hD, B, rfl⟩
    exact ⟨D⁻¹, E.inv_mem hD, _, parabolic_inv D B⟩

/-- The lower right two blocks of H have arbitrary column and fixed
bottom diagonal, with the middle diagonal in a specified subgroup. -/
def lowerBlock (L : (Matrix J J A)ˣ) (v : Matrix J K A) :
    (Matrix (J ⊕ K) (J ⊕ K) A)ˣ := upperRight v * leftDiag K L

theorem lowerBlock_val (L : (Matrix J J A)ˣ) (v : Matrix J K A) :
    (lowerBlock L v).val = fromBlocks L.val v 0 (1 : Matrix K K A) := by
  change fromBlocks 1 v 0 1 * fromBlocks L.val 0 0 1 = _
  simp [fromBlocks_multiply]

theorem lowerBlock_mul (D E : (Matrix J J A)ˣ) (v w : Matrix J K A) :
    lowerBlock D v * lowerBlock E w = lowerBlock (D * E) (D.val * w + v) := by
  apply Units.ext
  simp [lowerBlock_val, fromBlocks_multiply]

theorem lowerBlock_one : lowerBlock (1 : (Matrix J J A)ˣ) (0 : Matrix J K A) = 1 := by
  rw [lowerBlock, map_one, upperRight_zero, one_mul]

theorem lowerBlock_inv (D : (Matrix J J A)ˣ) (v : Matrix J K A) :
    (lowerBlock D v)⁻¹ = lowerBlock D⁻¹ (-(D.inv * v)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lowerBlock_mul, Matrix.mul_neg, ← Matrix.mul_assoc, D.val_inv, Matrix.one_mul,
    neg_add_cancel, mul_inv_cancel, lowerBlock_one]

def lowerSubgroup (K : Type) [Fintype K] [DecidableEq K] (E : Subgroup (Matrix J J A)ˣ) :
    Subgroup (Matrix (J ⊕ K) (J ⊕ K) A)ˣ where
  carrier := {g | ∃ D ∈ E, ∃ v, g = lowerBlock D v}
  one_mem' := ⟨1, E.one_mem, 0, lowerBlock_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨D, hD, v, rfl⟩ ⟨F, hF, w, rfl⟩
    exact ⟨D * F, E.mul_mem hD hF, _, lowerBlock_mul D F v w⟩
  inv_mem' := by
    rintro _ ⟨D, hD, v, rfl⟩
    exact ⟨D⁻¹, E.inv_mem hD, _, lowerBlock_inv D v⟩

def hSubgroup (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (E : Subgroup (Matrix J J A)ˣ) :
    Subgroup (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ :=
  parabolicSubgroup I (lowerSubgroup K E)

theorem hBlock_eq_parabolic (L : (Matrix J J A)ˣ) (v : Matrix J K A)
    (B : Matrix I J A) (c : Matrix I K A) :
    hBlock L v B c = parabolic (lowerBlock L v) (cols B c) := by
  apply Units.ext
  rw [hBlock_val, parabolic_val, lowerBlock_val]

theorem mem_hSubgroup (E : Subgroup (Matrix J J A)ˣ)
    (g : (Matrix (I ⊕ (J ⊕ K)) (I ⊕ (J ⊕ K)) A)ˣ) :
    g ∈ hSubgroup I K E ↔ ∃ L ∈ E, ∃ v B c, g = hBlock L v B c := by
  change (∃ W ∈ lowerSubgroup K E, ∃ C, g = parabolic W C) ↔ _
  constructor
  · rintro ⟨W, hW, C, rfl⟩
    obtain ⟨L, hL, v, rfl⟩ := hW
    let B : Matrix I J A := fun i j => C i (.inl j)
    let c : Matrix I K A := fun i k => C i (.inr k)
    have hC : cols B c = C := by
      apply Matrix.ext
      intro i s
      cases s <;> rfl
    exact ⟨L, hL, v, B, c, by rw [hBlock_eq_parabolic, hC]⟩
  · rintro ⟨L, hL, v, B, c, rfl⟩
    exact ⟨lowerBlock L v, ⟨L, hL, v, rfl⟩, cols B c, hBlock_eq_parabolic L v B c⟩

end Papers.LowTotalDegree.BCSHalting.MatrixBlockSubgroups
