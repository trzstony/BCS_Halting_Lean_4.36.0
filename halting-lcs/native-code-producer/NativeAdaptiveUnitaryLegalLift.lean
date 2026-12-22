import NativeAdaptiveUnitaryLegal
import NativeSequentialSparseLift

set_option autoImplicit false
namespace HaltingLCS.NativeSequentialUnitaryDensity
open Matrix
/-- The gate we use in every accepted path is precisely the selected
instrument's tensor-factor action on the original product basis. -/
theorem answerKraus_lift {P : Type*} [Fintype P] [DecidableEq P]
    (p : P) (d a : ℕ) (b : Fin a) (U : Matrix (Fin d) (Fin d) ℂ)
    (i j : P → Fin d) :
    sparseLift (localSelect p (fun x : Fin d => decide (x.val % a = b.val))) U i j =
      sparseLift (localSelect p (fun _ : Fin d => true)) (answerProjector d a b * U) i j := by
  rw [localLift_apply,localLift_apply]
  simp only [decide_eq_true_eq,true_and]
  by_cases hi : (i p).val % a = b.val <;>
      by_cases hj : ∀ q, q ≠ p → i q = j q <;>
      simp [hi,hj,answerProjector,Matrix.diagonal_mul]

end HaltingLCS.NativeSequentialUnitaryDensity
#print axioms HaltingLCS.NativeSequentialUnitaryDensity.answerKraus_lift
