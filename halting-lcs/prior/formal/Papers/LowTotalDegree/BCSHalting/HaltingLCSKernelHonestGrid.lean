module

public import Papers.LowTotalDegree.ProjectionPCPGrid
public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelExtraction
import Mathlib.Tactic

/-! Honest matrix and input grid interpolants. Interpolating the columns
one at a time makes the terminal cancellation an exact finite sum, without
calling a separate grid uniqueness theorem. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler

open Finset MvPolynomial ProjectionPCPGrid CVY
open scoped BigOperators

variable {F I J : Type} [Field F] {h m : ℕ}

abbrev Grid (h m : ℕ) := Fin m → Fin h
abbrev RowCol (F : Type) [Field F] (m : ℕ) := MvPolynomial (Fin (m + m)) F

def gridLeft (m : ℕ) : Fin m → Fin (m + m) := fun i => i.castAdd m

def gridRight (m : ℕ) : Fin m → Fin (m + m) := fun j => j.natAdd m

theorem eval_gridLeft (i j : Pt F m) (P : MvPolynomial (Fin m) F) :
    eval (Fin.addCases i j) (rename (gridLeft m) P) = eval i P := by
  rw [eval_rename]
  have hleft : (fun k => Fin.addCases i j k) ∘ gridLeft m = i :=
    by funext k; simp [gridLeft, Function.comp_apply]
  rw [hleft]

theorem eval_gridRight (i j : Pt F m) (P : MvPolynomial (Fin m) F) :
    eval (Fin.addCases i j) (rename (gridRight m) P) = eval j P := by
  rw [eval_rename]
  have hright : (fun k => Fin.addCases i j k) ∘ gridRight m = j :=
    by funext k; simp [-Fin.natAdd_eq_addNat, gridRight, Function.comp_apply]
  rw [hright]

def interpolateLinear (e : Fin h → F) :
    (Grid h m → F) →ₗ[F] MvPolynomial (Fin m) F where
  toFun := interpolate e
  map_add' a b := by
    unfold interpolate
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' r a := by
    unfold interpolate
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_sum]

/-- Tensor-product interpolation of a matrix, interpreted as interpolation
of each row polynomial through the column basis. -/
def matrixInterpolate (e : Fin h → F) (M : Grid h m → Grid h m → F) : RowCol F m :=
  ∑ b, rename (gridLeft m) (interpolate e (fun a => M a b)) *
    rename (gridRight m) (basisGrid e b)

theorem matrixInterpolate_degree (e : Fin h → F) (M : Grid h m → Grid h m → F) :
    (matrixInterpolate e M).totalDegree ≤ 2 * m * (h - 1) := by
  unfold matrixInterpolate
  refine totalDegree_finsetSum_le fun b _ => (totalDegree_mul _ _).trans ?_
  have hl := (totalDegree_rename_le (gridLeft m) _).trans
    (degree_interpolate_le e (fun a => M a b))
  have hr := (totalDegree_rename_le (gridRight m) _).trans (degree_basisGrid_le e b)
  rw [Nat.mul_assoc, two_mul]
  exact Nat.add_le_add hl hr

theorem eval_matrixInterpolate_column (e : Fin h → F) (he : Function.Injective e)
    (M : Grid h m → Grid h m → F) (i : Pt F m) (b : Grid h m) :
    eval (Fin.addCases i (e ∘ b)) (matrixInterpolate e M) =
      eval i (interpolate e (fun a => M a b)) := by
  classical
  simp only [matrixInterpolate, map_sum, map_mul, eval_gridLeft, eval_gridRight,
    eval_basisGrid e he]
  rw [sum_eq_single_of_mem b (mem_univ _) (fun c _ hc => by simp [Ne.symm hc])]
  simp

theorem eval_matrixInterpolate_grid (e : Fin h → F) (he : Function.Injective e)
    (M : Grid h m → Grid h m → F) (a b : Grid h m) :
    eval (Fin.addCases (e ∘ a) (e ∘ b)) (matrixInterpolate e M) = M a b := by
  rw [eval_matrixInterpolate_column e he, eval_interpolate e he]

section Padding

variable [Fintype I] [Fintype J] [Algebra Bit F]

def paddedInput (col : J ↪ Grid h m) : (J → Bit) →ₗ[Bit] (Grid h m → F) := by
  classical
  exact LinearMap.pi fun b =>
    ∑ j, if col j = b then (Algebra.linearMap Bit F).comp (LinearMap.proj j) else 0

theorem paddedInput_apply (col : J ↪ Grid h m) (x : J → Bit) (b : Grid h m) :
    paddedInput (F := F) col x b =
      ∑ j, if col j = b then algebraMap Bit F (x j) else 0 := by
  classical
  simp only [paddedInput, LinearMap.pi_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  split <;> rfl

theorem paddedInput_at (col : J ↪ Grid h m) (x : J → Bit) (j : J) :
    paddedInput (F := F) col x (col j) = algebraMap Bit F (x j) := by
  classical
  rw [paddedInput_apply, sum_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro a _ ha
    simp [col.injective.ne ha]

theorem paddedInput_off (col : J ↪ Grid h m) (x : J → Bit) (b : Grid h m)
    (hb : b ∉ Set.range col) : paddedInput (F := F) col x b = 0 := by
  classical
  rw [paddedInput_apply]
  apply sum_eq_zero
  intro j _
  simp only [ite_eq_right (fun h => hb ⟨j,h⟩)]

/-- Extend all missing rows and columns by zero. -/
def paddedMatrix (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit) :
    Grid h m → Grid h m → F := by
  classical
  exact fun a b => ∑ i, if row i = a then paddedInput col (M i) b else 0

theorem paddedMatrix_row (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit)
    (i : I) (b : Grid h m) : paddedMatrix (F := F) row col M (row i) b = paddedInput col (M i) b := by
  classical
  rw [paddedMatrix, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro r _ hr
    simp [row.injective.ne hr]

theorem paddedMatrix_off (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit)
    (a b : Grid h m) (ha : a ∉ Set.range row) : paddedMatrix (F := F) row col M a b = 0 := by
  classical
  unfold paddedMatrix
  exact sum_eq_zero fun i _ => by simp only [ite_eq_right (fun h => ha ⟨i,h⟩)]

def paddedInputPoly (e : Fin h → F) (col : J ↪ Grid h m) :
    (J → Bit) →ₗ[Bit] MvPolynomial (Fin m) F :=
  ((interpolateLinear (m := m) e).restrictScalars Bit).comp (paddedInput col)

theorem eval_paddedInputPoly (e : Fin h → F) (he : Function.Injective e)
    (col : J ↪ Grid h m) (x : J → Bit) (b : Grid h m) :
    eval (e ∘ b) (paddedInputPoly e col x) = paddedInput col x b :=
  eval_interpolate e he (paddedInput col x) b

theorem paddedInputPoly_degree (e : Fin h → F) (col : J ↪ Grid h m) (x : J → Bit) :
    (paddedInputPoly e col x).totalDegree ≤ m * (h - 1) :=
  degree_interpolate_le e (paddedInput col x)

theorem terminal_grid_zero (e : Fin h → F) (he : Function.Injective e)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (M : I → J → Bit)
    (x : J → Bit) (hker : ∀ i, ∑ j, M i j * x j = 0) (i : Pt F m) :
    (∑ b, eval (Fin.addCases i (e ∘ b)) (matrixInterpolate e (paddedMatrix row col M)) *
      eval (e ∘ b) (paddedInputPoly e col x)) = 0 := by
  classical
  let g (a : Grid h m) (b : Grid h m) := paddedMatrix (F := F) row col M a b
  let y (b : Grid h m) := paddedInput (F := F) col x b
  have hSum (a : Grid h m) : ∑ b, g a b * y b = 0 := by
    by_cases ha : a ∈ Set.range row
    · obtain ⟨r,rfl⟩ := ha
      let z (b : Grid h m) := g (row r) b * y b
      have hreindex : ∑ j, z (col j) = ∑ b, z b := by
        rw [← sum_map]
        apply sum_subset (subset_univ _)
        intro b _ hb
        have hn : b ∉ Set.range col := fun ⟨j,h⟩ =>
          hb (mem_map.mpr ⟨j, mem_univ _, h⟩)
        simp [z, y, paddedInput_off col x b hn]
      change (∑ b, z b) = 0
      rw [← hreindex]
      dsimp only [z]
      simp only [g, y, paddedMatrix_row, paddedInput_at, ← map_mul, ← map_sum, hker, map_zero]
    · exact sum_eq_zero fun b _ => by simp [g, paddedMatrix_off row col M a b ha]
  simp only [eval_matrixInterpolate_column e he, eval_paddedInputPoly e he]
  change (∑ b, eval i (interpolate e (fun a => g a b)) * y b) = 0
  simp only [interpolate, map_sum, map_mul, eval_C, sum_mul]
  rw [sum_comm]
  calc
    (∑ a, ∑ b, (g a b * eval i (basisGrid e a)) * y b) =
        ∑ a, (∑ b, g a b * y b) * eval i (basisGrid e a) := by
      apply sum_congr rfl
      intro a _
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by ring
    _ = 0 := by simp only [hSum, zero_mul, sum_const_zero]

end Padding

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSampler
