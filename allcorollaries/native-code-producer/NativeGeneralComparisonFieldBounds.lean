import NativeCVYDenseLocations
import Papers.LowTotalDegree.BCSHalting.CVYBitConcreteSoundness

/-! Both quadratic soundness thresholds are met by the actual emitted
field. No replacement by the older, larger field is necessary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting CVY
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open HaltingLCS.NativeCVYLines (manuscriptTarget manuscriptFieldBits)
open HaltingLCS.NativeConcreteKernel (K nativeField_card)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (P : Vector Bit (manuscriptFieldBits n+1))
variable [Fact (Irreducible (Modulus P))] [Fact (Modulus P).Monic]
  [Fact ((Modulus P).natDegree = manuscriptFieldBits n)]

theorem manuscript_field_full_bound : manuscriptTarget n ≤ Fintype.card (K P) := by
  rw [nativeField_card]
  exact Nat.le_pow_clog (by decide) _

theorem manuscript_field_soundness_bounds :
    8 * (bitInnerDim n + 1) * (bitInnerDim n + 1)^2 ≤ Fintype.card (K P) ∧
    8 * (bitOuterDim n + 1) * (bitOuterTestDegree n + 1)^2 ≤ Fintype.card (K P) := by
  have hwide : 8 * (bitOuterDim n + bitInnerDim n + 1) * (bitOuterTestDegree n + 1)^2 ≤
      Fintype.card (K P) := (le_max_right ..).trans (manuscript_field_full_bound P)
  constructor
  · refine le_trans (Nat.mul_le_mul ?_ ?_) hwide
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact Nat.pow_le_pow_left (Nat.succ_le_succ (bitInnerDim_le_outerDegree n)) _
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hwide

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.manuscript_field_soundness_bounds
