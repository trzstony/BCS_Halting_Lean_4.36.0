import NativeKernelResources
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeComparisonSize

/-! Real admissions for the three nested Fourier mask dimensions.
The unary budget is a fixed polynomial, not an input promise or a
budget computed from unbounded answer widths. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option exponentiation.threshold 4096
namespace HaltingLCS.NativeKernelFourierBudget

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks
open Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler.Chosen
open HaltingLCSCodeRelations
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)

def budget (n : ℕ) : ℕ := sizeBase n ^ comparisonWidthFactor

theorem budget_polytime : ComputableInPolyTime budget encUnary encUnary := by
  have hs : ComputableInPolyTime sizeBase encUnary encUnary :=
    (unary_mul' (const 2) kernelN_polytime).of_enc_eq (fun _ => rfl)
  exact (unary_pow comparisonWidthFactor).comp hs

theorem admitsExact {n width : ℕ} (hw : width ≤ comparisonWidthFactor * gridSide n) :
    2 ^ width ≤ budget n := by
  calc
    _ ≤ 2 ^ (gridSide n * comparisonWidthFactor) :=
      Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm (gridSide n)] using hw)
    _ = (2 ^ gridSide n) ^ comparisonWidthFactor := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (CVY.cvyTwoPowGridSide_le n) _

theorem admits {n width : ℕ} (hw : width ≤ comparisonWidthFactor * gridSide n) :
    2 ^ width ≤ nativeLayoutFieldBudget (budget n) :=
  (admitsExact hw).trans (by unfold nativeLayoutFieldBudget; omega)


end HaltingLCS.NativeKernelFourierBudget

#print axioms HaltingLCS.NativeKernelFourierBudget.budget_polytime
#print axioms HaltingLCS.NativeKernelFourierBudget.admits

#print axioms HaltingLCS.NativeKernelFourierBudget.admitsExact
