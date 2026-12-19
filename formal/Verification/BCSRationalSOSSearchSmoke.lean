import Papers.LowTotalDegree.BCSHalting.MatrixRationalSOSCandidate

open Papers.LowTotalDegree.BCSHalting
open MatrixRationalSOSSearch GaussianRationalSOSResidual RationalSOSWordChecker
open PrimitiveGaussianCodes
open HaltingGroupWitness (Word)

def label (_ : Unit) : MatrixMachineWitness.Letter 0 :=
  .inr (.inr (.inr 0))

example : eqWord 0 label [((), false), ((), false)] [] = true := by decide
example : eqWord 0 label [((), false)] [] = false := by decide

def target : Poly (Word Unit) := []

theorem targetSOS : RationalSOS (interpret (denote 0 label) target) := by
  exact ⟨[], rfl, by simp⟩

-- Run the actual unbounded search with a small known mathematical witness.
#eval search 0 label target targetSOS

-- An explicit nonzero Gram identity checked in the actual matrix group.
#eval accepts (eqWord 0 label) List.append HaltingGroupWitness.wordInverse
  ([([], oneG)] : Poly (Word Unit)) [(oneCode, [([], oneG)])]
