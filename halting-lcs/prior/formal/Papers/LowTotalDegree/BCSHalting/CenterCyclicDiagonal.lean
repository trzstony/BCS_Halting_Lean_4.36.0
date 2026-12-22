module
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Cyclic shifts of the actual coordinate basis average a diagonal matrix
to its normalized trace scalar. This finite family works in every
nonzero block rank. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterCyclicDiagonal
open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} [NeZero n]
local notation "D" => Matrix (Fin n) (Fin n) ℂ

def shift (s : Fin n) : Equiv.Perm (Fin n) := Equiv.addRight s

def permUnitary (σ : Equiv.Perm (Fin n)) : unitary D :=
  ⟨σ.permMatrix ℂ, Unitary.mem_iff.mpr (by
    change (σ.permMatrix ℂ)ᴴ * σ.permMatrix ℂ = 1 ∧
      σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, ← permMatrix_mul, mul_inv_cancel,
      inv_mul_cancel, permMatrix_one]
    exact ⟨rfl, rfl⟩)⟩

theorem shift_diag (d : Fin n → ℂ) (s : Fin n) :
    ((permUnitary (shift s) : unitary D) : D) * diagonal d *
        (((permUnitary (shift s) : unitary D) : D)ᴴ) =
      diagonal (fun j => d (j + s)) := by
  change (shift s).permMatrix ℂ * diagonal d * ((shift s).permMatrix ℂ)ᴴ = _
  rw [conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagonal, shift]
  · have hn : i + s ≠ j + s := fun he => h (add_right_cancel he)
    simp [diagonal, shift, hn, h]

theorem cyclic_diagonal_average (d : Fin n → ℂ) :
    ((n : ℂ)⁻¹) • ∑ s : Fin n,
      ((permUnitary (shift s) : unitary D) : D) * diagonal d *
        (((permUnitary (shift s) : unitary D) : D)ᴴ) =
      (((n : ℂ)⁻¹) * ∑ j, d j) • (1 : D) := by
  simp_rw [shift_diag]
  ext i j
  by_cases he : i = j
  · subst j
    change ((n : ℂ)⁻¹) * ((∑ s : Fin n, diagonal (fun j => d (j + s))) : D) i i =
      (((n : ℂ)⁻¹) * ∑ t, d t) * (1 : D) i i
    simp only [Matrix.sum_apply, diagonal_apply_eq, one_apply_eq, mul_one]
    congr 1
    exact Finset.sum_equiv (Equiv.addLeft i) (by simp) (fun _ _ => rfl)
  · have hz (s : Fin n) : (diagonal (fun j => d (j + s)) : D) i j = 0 :=
      diagonal_apply_ne _ he
    change ((n : ℂ)⁻¹) * ((∑ s : Fin n, diagonal (fun j => d (j + s))) : D) i j =
      (((n : ℂ)⁻¹) * ∑ t, d t) * (1 : D) i j
    simp only [Matrix.sum_apply, hz, sum_const_zero, Matrix.one_apply_ne he, mul_zero]

end Papers.LowTotalDegree.BCSHalting.CenterCyclicDiagonal
