module

public import Papers.LowTotalDegree.BCSHalting.MatrixBlockDecomposition
import Mathlib.Tactic

/-! Identify every counted block factor with its concrete elementary
matrix position. The statements use the same three-block basis as the
exact factorization. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries

open Matrix MatrixBlockDecomposition FiniteMatrixSpecialization

variable {I J K A : Type} [Ring A]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev HIndex (I J K : Type) := I ⊕ (J ⊕ K)
abbrev HUnits (I J K A : Type) [Ring A] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] :=
  (Matrix (HIndex I J K) (HIndex I J K) A)ˣ

def bSingle (K : Type) [Fintype K] [DecidableEq K] (i : I) (j : J) (a : A) :
    HUnits I J K A :=
  transvectionUnit (.inl i) (.inr (.inl j)) (by simp) a

def vSingle (I : Type) [Fintype I] [DecidableEq I] (j : J) (k : K) (a : A) :
    HUnits I J K A :=
  transvectionUnit (.inr (.inl j)) (.inr (.inr k)) (by simp) a

def cSingle (J : Type) [Fintype J] [DecidableEq J] (i : I) (k : K) (a : A) :
    HUnits I J K A :=
  transvectionUnit (.inl i) (.inr (.inr k)) (by simp) a

def midSingle (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {j l : J} (hjl : j ≠ l) (a : A) : HUnits I J K A :=
  transvectionUnit (.inr (.inl j)) (.inr (.inl l)) (by simpa using hjl) a

theorem rightDiag_transvection (I : Type) [Fintype I] [DecidableEq I]
    {j k : J} (hjk : j ≠ k) (a : A) :
    rightDiag I (transvectionUnit j k hjk a) =
      transvectionUnit (.inr j) (.inr k) (by simpa using hjk) a := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [rightDiag, transvectionUnit, Matrix.single, Matrix.one_apply]

theorem leftDiag_transvection (K : Type) [Fintype K] [DecidableEq K]
    {j k : J} (hjk : j ≠ k) (a : A) :
    leftDiag K (transvectionUnit j k hjk a) =
      transvectionUnit (.inl j) (.inl k) (by simpa using hjk) a := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [leftDiag, transvectionUnit, Matrix.single, Matrix.one_apply]

theorem midSingle_eq_diagonal {j l : J} (hjl : j ≠ l) (a : A) :
    midSingle I K hjl a = rightDiag I (leftDiag K (transvectionUnit j l hjl a)) := by
  rw [leftDiag_transvection, rightDiag_transvection]
  rfl

omit [Fintype I] [Fintype J] [Fintype K] in
theorem colsLeft_single (i : I) (j : J) (a : A) :
    colsLeft (Matrix.single i j a) = Matrix.single i (Sum.inl j : J ⊕ K) a := by
  apply Matrix.ext
  intro x y
  rcases y with y | y <;> simp [colsLeft, cols, Matrix.single]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem colsRight_single (i : I) (k : K) (a : A) :
    colsRight (Matrix.single i k a) = Matrix.single i (Sum.inr k : J ⊕ K) a := by
  apply Matrix.ext
  intro x y
  rcases y with y | y <;> simp [colsRight, cols, Matrix.single]

theorem bFactor_single (i : I) (j : J) (a : A) :
    upperRight (colsLeft (Matrix.single i j a)) = bSingle K i j a := by
  rw [colsLeft_single, upperRight_single]
  rfl

theorem cFactor_single (i : I) (k : K) (a : A) :
    upperRight (colsRight (Matrix.single i k a)) = cSingle J i k a := by
  rw [colsRight_single, upperRight_single]
  rfl

theorem vFactor_single (j : J) (k : K) (a : A) :
    rightDiag I (upperRight (Matrix.single j k a)) = vSingle I j k a := by
  rw [upperRight_single, rightDiag_transvection]
  rfl

end Papers.LowTotalDegree.BCSHalting.MatrixBlockFactorEntries
