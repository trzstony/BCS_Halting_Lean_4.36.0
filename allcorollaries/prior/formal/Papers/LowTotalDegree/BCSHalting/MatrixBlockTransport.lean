module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries
public import Papers.LowTotalDegree.BCSHalting.MatrixGroupGeneration
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! Exact coordinate change between the block-factor basis and the fixed
machine-generator matrix coordinates. The coordinate equivalence and
unit-group reindexing are explicit. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockTransport

open Matrix in
-- The ambient coordinate change is functorial on matrix units.
def unitsReindex {ι κ A : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Ring A]
    (e : ι ≃ κ) : (Matrix ι ι A)ˣ →* (Matrix κ κ A)ˣ :=
  Units.map (Matrix.reindexRingEquiv A e).toRingHom

open FiniteMatrixSpecialization MatrixBlockFactorEntries MatrixBlockDecomposition
open MatrixMachineWitness MatrixGroupGeneration

theorem unitsReindex_transvection {ι κ A : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Ring A]
    (e : ι ≃ κ) {i j : ι} (hij : i ≠ j) (a : A) :
    unitsReindex e (transvectionUnit i j hij a) =
      transvectionUnit (e i) (e j) (e.injective.ne hij) a := by
  apply Units.ext
  change Matrix.reindexRingEquiv A e (1 + Matrix.single i j a) =
    1 + Matrix.single (e i) (e j) a
  rw [map_add, map_one]
  congr 1
  apply Matrix.ext
  intro x y
  change Matrix.single i j a (e.symm x) (e.symm y) = Matrix.single (e i) (e j) a x y
  have hi : i = e.symm x ↔ e i = x := by
    constructor
    · rintro rfl
      exact e.apply_symm_apply x
    · intro h
      apply e.injective
      exact h.trans (e.apply_symm_apply x).symm
  have hj : j = e.symm y ↔ e j = y := by
    constructor
    · rintro rfl
      exact e.apply_symm_apply y
    · intro h
      apply e.injective
      exact h.trans (e.apply_symm_apply y).symm
  simp [Matrix.single, hi, hj]

/-- Identifies ordered top, middle and marked coordinates. -/
def split (n : ℕ) : HIndex (Fin (n + 3)) (Fin 4) Unit ≃ Index n :=
  ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr finOneEquiv.symm)).trans
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)

@[simp] theorem split_top (n : ℕ) (i : Fin (n + 3)) : split n (.inl i) = top n i :=
  Fin.ext rfl

@[simp] theorem split_middle (n : ℕ) (j : Fin 4) : split n (.inr (.inl j)) = middle n j :=
  Fin.ext rfl

@[simp] theorem split_last (n : ℕ) : split n (.inr (.inr ())) = last n :=
  Fin.ext rfl

def inMachine (n : ℕ) : HUnits (Fin (n + 3)) (Fin 4) Unit A →* G n :=
  unitsReindex (split n)

theorem inMachine_b (n : ℕ) (i : Fin (n + 3)) (j : Fin 4) (a : A) :
    inMachine n (bSingle Unit i j a) = bEntry n i j a := by
  simp only [inMachine, bSingle, unitsReindex_transvection, split_top, split_middle, bEntry]

theorem inMachine_v (n : ℕ) (j : Fin 4) (a : A) :
    inMachine n (vSingle (Fin (n + 3)) j () a) = vEntry n j a := by
  simp only [inMachine, vSingle, unitsReindex_transvection, split_middle, split_last, vEntry]

theorem inMachine_c (n : ℕ) (i : Fin (n + 3)) (a : A) :
    inMachine n (cSingle (Fin 4) i () a) = cEntry n i a := by
  simp only [inMachine, cSingle, unitsReindex_transvection, split_top, split_last, cEntry]

theorem inMachine_mid (n : ℕ) {j l : Fin 4} (hjl : j ≠ l) (a : A) :
    inMachine n (midSingle (Fin (n + 3)) Unit hjl a) =
      transvectionUnit (middle n j) (middle n l) ((middle n).injective.ne hjl) a := by
  simp only [inMachine, midSingle, unitsReindex_transvection, split_middle]

end Papers.LowTotalDegree.BCSHalting.MatrixBlockTransport
