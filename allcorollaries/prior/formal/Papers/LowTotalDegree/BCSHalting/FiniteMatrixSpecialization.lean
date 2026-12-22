module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! Specialization of the matrix-word tests to a finite ring image. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteMatrixSpecialization

open Matrix

variable {ι A B Γ : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Ring B]

def specialize (f : A →+* B) : (Matrix ι ι A)ˣ →* (Matrix ι ι B)ˣ :=
  Units.map (f.mapMatrix : Matrix ι ι A →+* Matrix ι ι B)

def transvectionUnit (i j : ι) (hij : i ≠ j) (c : A) : (Matrix ι ι A)ˣ where
  val := 1 + Matrix.single i j c
  inv := 1 + Matrix.single i j (-c)
  val_inv := by
    simp [Matrix.add_mul, Matrix.mul_add, hij.symm, add_assoc, ← Matrix.single_add]
  inv_val := by
    simp [Matrix.add_mul, Matrix.mul_add, hij.symm, add_assoc, ← Matrix.single_add]

theorem specialize_transvection (f : A →+* B) {i j : ι} (hij : i ≠ j) (c : A) :
    specialize f (transvectionUnit i j hij c) =
      transvectionUnit i j hij (f c) := by
  apply Units.ext
  change f.mapMatrix (1 + Matrix.single i j c) = 1 + Matrix.single i j (f c)
  rw [map_add, map_one]
  congr 1
  ext x y
  by_cases h : i = x ∧ j = y <;> simp [Matrix.single, h]

theorem transvection_ne_one {i j : ι} (hij : i ≠ j) {c : A} (hc : c ≠ 0) :
    transvectionUnit i j hij c ≠ (1 : (Matrix ι ι A)ˣ) := by
  intro he
  have hh := congrArg (fun u : (Matrix ι ι A)ˣ => u.val i j) he
  exact hc (by simpa [transvectionUnit, Matrix.single, hij]
    using hh)

theorem transvectionUnit_zero {i j : ι} (hij : i ≠ j) :
    transvectionUnit i j hij (0 : A) = 1 := by
  apply Units.ext
  simp [transvectionUnit]

theorem transvectionUnit_mul {i j : ι} (hij : i ≠ j) (c d : A) :
    transvectionUnit i j hij c * transvectionUnit i j hij d = transvectionUnit i j hij (c + d) := by
  apply Units.ext
  change (1 + Matrix.single i j c) * (1 + Matrix.single i j d) = 1 + Matrix.single i j (c + d)
  simp [Matrix.add_mul, Matrix.mul_add, hij.symm, add_assoc, ← Matrix.single_add]

theorem transvectionUnit_involutory {i j : ι} (hij : i ≠ j) {c : A} (hc : c + c = 0) :
    transvectionUnit i j hij c * transvectionUnit i j hij c = 1 := by
  rw [transvectionUnit_mul, hc, transvectionUnit_zero]

theorem specialize_word (f : A →+* B) (u : Γ → (Matrix ι ι A)ˣ) (w : FreeGroup Γ) :
    FreeGroup.lift (fun i => specialize f (u i)) w = specialize f (FreeGroup.lift u w) := by
  have he : FreeGroup.lift (fun i => specialize f (u i)) =
      (specialize f).comp (FreeGroup.lift u) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact congrFun (congrArg DFunLike.coe he) w

end Papers.LowTotalDegree.BCSHalting.FiniteMatrixSpecialization
