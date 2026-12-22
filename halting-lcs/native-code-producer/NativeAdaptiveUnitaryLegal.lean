import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
open scoped BigOperators

/-- Classical answer projection in the packed finite basis. -/
def answerProjector (d a : ℕ) (b : Fin a) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => if i.val % a = b.val then 1 else 0

theorem answerProjector_herm (d a : ℕ) (b : Fin a) :
    (answerProjector d a b)ᴴ = answerProjector d a b := by
  ext i j
  by_cases h : i = j
  · subst j; simp [answerProjector]
  · simp [answerProjector,h,Ne.symm h]

theorem answerProjector_idem (d a : ℕ) (b : Fin a) :
    answerProjector d a b * answerProjector d a b = answerProjector d a b := by
  rw [answerProjector,Matrix.diagonal_mul_diagonal]
  congr
  funext i
  split <;> simp

theorem answerProjector_sum (d a : ℕ) (ha : 0 < a) :
    (∑ b : Fin a, answerProjector d a b) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sum_apply,answerProjector,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (⟨i.val % a,Nat.mod_lt _ ha⟩ : Fin a)]
    · simp
    · intro b _ hb
      have hh : i.val % a ≠ b.val := fun he => hb (Fin.ext he.symm)
      simp [hh]
    · simp
  · simp [answerProjector,h]

/-- The numerical unitary strategy is a legal finite instrument: it has one
Kraus operator for each public answer and the completeness equation holds. -/
theorem answerKraus_complete (d a : ℕ) (ha : 0 < a)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    (∑ b : Fin a, (answerProjector d a b * U)ᴴ * (answerProjector d a b * U)) = 1 := by
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    _ = ∑ b : Fin a, Uᴴ * answerProjector d a b * U := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.conjTranspose_mul,answerProjector_herm,Matrix.mul_assoc,
        ← Matrix.mul_assoc (answerProjector d a b),answerProjector_idem]
      rw [Matrix.mul_assoc]
    _ = Uᴴ * (∑ b : Fin a, answerProjector d a b) * U := by
      simp only [Matrix.mul_sum,Matrix.sum_mul]
    _ = 1 := by rw [answerProjector_sum d a ha,Matrix.mul_one,hu]

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.answerKraus_complete
