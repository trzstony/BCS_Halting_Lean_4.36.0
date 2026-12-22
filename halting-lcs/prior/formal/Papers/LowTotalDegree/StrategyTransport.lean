module

public import Papers.LowTotalDegree.StrategyOutcomes
import Mathlib.Tactic

/-! Outcome grouping and restrictions commute with one another and compose exactly. -/

@[expose] public section

namespace Papers.LowTotalDegree.StrategyMatrix

open Finset Matrix Cslib.Quantum

variable {n m k A B : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable [Fintype k] [DecidableEq k] [Fintype A] [Fintype B] [DecidableEq B]

omit [Fintype n] [DecidableEq k] in
theorem comp_isometry {U : Matrix k m ℂ} {V : Matrix m n ℂ} (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hV]

/-- Two compressions can be collapsed to their composed isometry. -/
theorem compressPOVM_comp (U : Matrix k m ℂ) (V : Matrix m n ℂ) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (M : POVM A k) :
    compressPOVM V hV (compressPOVM U hU M) =
      compressPOVM (U * V) (comp_isometry hU hV) M := by
  apply POVM.ext
  intro a
  change Vᴴ * (Uᴴ * M.effect a * U) * V = (U * V)ᴴ * M.effect a * (U * V)
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Compression does not change which outcomes are grouped together. -/
theorem compressPOVM_map (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (M : POVM A m)
    (f : A → B) : compressPOVM U hU (mapOutcome f M) = mapOutcome f (compressPOVM U hU M) := by
  apply POVM.ext
  intro b
  change Uᴴ * (∑ a ∈ univ.filter (fun a => f a = b), M.effect a) * U =
    ∑ a ∈ univ.filter (fun a => f a = b), Uᴴ * M.effect a * U
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- A zero effect remains zero after extension unless it is the chosen fallback label. -/
theorem extendPOVM_effect_zero [DecidableEq A] (U : Matrix m n ℂ) (hU : Uᴴ * U = 1)
    (M : POVM A n) {a a₀ : A} (h : M.effect a = 0) (h₀ : a ≠ a₀) :
    (extendPOVM U hU M a₀).effect a = 0 := by
  simp [extendPOVM, h, h₀]

end Papers.LowTotalDegree.StrategyMatrix
