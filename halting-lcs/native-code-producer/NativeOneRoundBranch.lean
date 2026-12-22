import NativeAdaptiveUnitaryLegalLift
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace HaltingLCS.NativeSequentialUnitaryDensity

open Matrix
open scoped BigOperators Kronecker
noncomputable section

def leftLift (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  sparseLift (localSelect (0 : Fin 2) (fun _ : Fin d => true)) K

def rightLift (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  sparseLift (localSelect (1 : Fin 2) (fun _ : Fin d => true)) K

theorem leftLift_reindex (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ) :
    (leftLift d K).submatrix (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm =
      K ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  rcases i with ⟨i0,i1⟩
  rcases j with ⟨j0,j1⟩
  simp only [Matrix.submatrix_apply,leftLift,localLift_apply,Matrix.kronecker_apply,decide_eq_true_eq,true_and]
  have h (q : Fin 2) :
      (q ≠ 0 → (finTwoArrowEquiv (Fin d)).symm (i0,i1) q =
        (finTwoArrowEquiv (Fin d)).symm (j0,j1) q) ↔ (q ≠ 0 → i1 = j1) := by
    fin_cases q <;> simp [finTwoArrowEquiv]
  have he : (∀ q : Fin 2, q ≠ 0 → (finTwoArrowEquiv (Fin d)).symm (i0,i1) q =
      (finTwoArrowEquiv (Fin d)).symm (j0,j1) q) ↔ i1 = j1 := by
    constructor
    · intro hh
      exact hh 1 (by decide)
    · intro hh q hq
      exact ((h q).mpr (fun _ => hh)) hq
  by_cases hi : i1 = j1 <;> simp [he,hi,Matrix.one_apply,finTwoArrowEquiv]

theorem rightLift_reindex (d : ℕ) (K : Matrix (Fin d) (Fin d) ℂ) :
    (rightLift d K).submatrix (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ K := by
  ext i j
  rcases i with ⟨i0,i1⟩
  rcases j with ⟨j0,j1⟩
  simp only [Matrix.submatrix_apply,rightLift,localLift_apply,Matrix.kronecker_apply,decide_eq_true_eq,true_and]
  have h (q : Fin 2) :
      (q ≠ 1 → (finTwoArrowEquiv (Fin d)).symm (i0,i1) q =
        (finTwoArrowEquiv (Fin d)).symm (j0,j1) q) ↔ (q ≠ 1 → i0 = j0) := by
    fin_cases q <;> simp [finTwoArrowEquiv]
  have he : (∀ q : Fin 2, q ≠ 1 → (finTwoArrowEquiv (Fin d)).symm (i0,i1) q =
      (finTwoArrowEquiv (Fin d)).symm (j0,j1) q) ↔ i0 = j0 := by
    constructor
    · intro hh
      exact hh 0 (by decide)
    · intro hh q hq
      exact ((h q).mpr (fun _ => hh)) hq
  by_cases hi : i0 = j0 <;> simp [he,hi,Matrix.one_apply,finTwoArrowEquiv]

/-- Bob's gate after Alice's gate equals the tensor of their two announced
Kraus operators. It does not contain an operation controlled by Alice's bit. -/
theorem ordered_branch_reindex (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (rightLift d B * leftLift d A).submatrix
      (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm = A ⊗ₖ B := by
  let e := (finTwoArrowEquiv (Fin d)).symm
  rw [← Matrix.submatrix_mul_equiv (rightLift d B) (leftLift d A) e e e,
    leftLift_reindex,rightLift_reindex, ← Matrix.mul_kronecker_mul,one_mul,mul_one]


theorem energy_born {n : Type} [Fintype n] (v : n → ℂ) :
    energy v = (star v ⬝ᵥ v).re := by
  unfold energy dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- Born branch contraction without normalizing or assuming projectivity. -/
theorem energy_mulVec_kraus {m n : Type} [Fintype m] [Fintype n]
    (K : Matrix m n ℂ) (v : n → ℂ) :
    energy (K *ᵥ v) = (star v ⬝ᵥ ((Kᴴ * K) *ᵥ v)).re := by
  rw [energy_born, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem tensor_branch_energy {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (v : (Fin d × Fin d) → ℂ) :
    energy ((A ⊗ₖ B) *ᵥ v) = (star v ⬝ᵥ (((Aᴴ * A) ⊗ₖ (Bᴴ * B)) *ᵥ v)).re := by
  rw [energy_mulVec_kraus,Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

theorem outcome_effect (d a : ℕ) (b : Fin a) (U : Matrix (Fin d) (Fin d) ℂ) :
    (answerProjector d a b * U)ᴴ * (answerProjector d a b * U) =
      Uᴴ * answerProjector d a b * U := by
  rw [Matrix.conjTranspose_mul,answerProjector_herm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (answerProjector d a b),answerProjector_idem,Matrix.mul_assoc]

end
end HaltingLCS.NativeSequentialUnitaryDensity

#print axioms HaltingLCS.NativeSequentialUnitaryDensity.ordered_branch_reindex
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.tensor_branch_energy
