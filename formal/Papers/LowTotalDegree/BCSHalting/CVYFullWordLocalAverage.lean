module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixMean
public import Papers.LowTotalDegree.BCSHalting.CVYFullNormalLocalEnergy
import Mathlib.Tactic

/-! The exact means of the two local branches of the CVY ticket law. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullWordLocalAverage

open Matrix CVYFullMatrixPoincare CVYFullMatrixMean CVYFullLocalEnergy
open CVYFullNormalLocalEnergy CVYFullMatrixWalkEnergy

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def orient (U : unitary M) (b : Bool) : unitary M := if b then U⁻¹ else U

def optionalLeft (U : unitary M) (b : Bool) : M := if b then (U : M) else 1

def optionalRight (U : unitary M) (b : Bool) : M := if b then (U : M)ᴴ else 1

theorem relatorHalf_adjoint (U : unitary M) : relatorHalf U⁻¹ = (relatorHalf U)ᴴ := by
  simp only [relatorHalf, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one]
  rfl

theorem orient_mean (U : unitary M) (X : M) :
    mean (fun b : Bool => (orient U b : M) * X * (orient U b : M)ᴴ) =
      localMap (U : M) X := by
  have h : (fun b : Bool => (orient U b : M) * X * (orient U b : M)ᴴ) =
      fun b => if b then (U : M)ᴴ * X * (U : M) else (U : M) * X * (U : M)ᴴ := by
    funext b
    cases b
    · rfl
    · change (U : M)ᴴ * X * (U : M)ᴴᴴ = (U : M)ᴴ * X * (U : M)
      rw [Matrix.conjTranspose_conjTranspose]
  rw [h, mean_bool, localMap_apply, mid, add_comm ((U : M)ᴴ * X * (U : M))]
  rfl

theorem optional_mean_left (U : unitary M) :
    mean (optionalLeft U) = relatorHalf U := by
  unfold optionalLeft
  rw [mean_bool, mid, relatorHalf, add_comm (U : M) 1]

theorem optional_mean_right (U : unitary M) :
    mean (optionalRight U) = (relatorHalf U)ᴴ := by
  unfold optionalRight
  rw [mean_bool, mid, ← relatorHalf_adjoint, relatorHalf, add_comm (U : M)ᴴ 1]
  rfl

theorem independent_insertions_mean (U : unitary M) (X : M) :
    mean (fun bits : Bool × Bool => optionalLeft U bits.1 * X * optionalRight U bits.2) =
      relatorHalf U * X * (relatorHalf U)ᴴ := by
  rw [mean_prod_fun (fun (l r : Bool) => optionalLeft U l * X * optionalRight U r)]
  simp_rw [mean_mul_left (_ * X), optional_mean_right]
  rw [mean_mul_right, mean_mul_right, optional_mean_left]

theorem relator_insertions_mean (U : unitary M) (X : M) :
    mean (fun bits : Bool × Bool × Bool => optionalLeft (orient U bits.1) bits.2.1 * X *
      optionalRight (orient U bits.1) bits.2.2) = localMap (relatorHalf U) X := by
  rw [mean_prod_fun (fun (b : Bool) (p : Bool × Bool) =>
    optionalLeft (orient U b) p.1 * X * optionalRight (orient U b) p.2)]
  simp_rw [independent_insertions_mean]
  have h : (fun b : Bool => relatorHalf (orient U b) * X * (relatorHalf (orient U b))ᴴ) =
      fun b => if b then (relatorHalf U)ᴴ * X * relatorHalf U
        else relatorHalf U * X * (relatorHalf U)ᴴ := by
    funext b
    cases b
    · rfl
    · simp only [orient, ↓reduceIte, relatorHalf_adjoint, Matrix.conjTranspose_conjTranspose]
  rw [h, mean_bool, localMap_apply, mid, add_comm ((relatorHalf U)ᴴ * X * relatorHalf U)]
  rfl

end Papers.LowTotalDegree.BCSHalting.CVYFullWordLocalAverage
