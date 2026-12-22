import NativeActualRootHonestLinear
import Papers.LowTotalDegree.BCSHalting.HaltingLCSCodeFourier

/-! The actual emitted root equations present the precise label
evaluation code of the honest ambient basis. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace HaltingLCS.NativeActualRootCodeEq

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeView HaltingLCSCodeRelations
open HaltingLCS.NativeRootKernelChecks (Input labels checks checks_exact)
open HaltingLCS.NativeActualRootHonestLinear (ambientWidth ambientWidth_exact label)

noncomputable section

private theorem readout_eq (d : ℕ) (cs : List NativeCoefficientRows.Row) :
    NativeLegalLinearImage.readout d cs =
      evalCodeMap (fun j => NativeBinarySelection.rowVec d (cs.get j)) := by
  apply LinearMap.ext
  intro x
  funext j
  change NativeBinarySelection.rowVec d (cs.get j) ⬝ᵥ x =
    x ⬝ᵥ NativeBinarySelection.rowVec d (cs.get j)
  exact dotProduct_comm _ _

theorem actual_root_code (x : Input) (hw : ∀ b ∈ labels x, b.length = x.1) :
    NativeBinaryNullspace.equations (labels x).length (checks x) =
      prescribedCode (label x) := by
  rw [checks_exact x hw, readout_eq]
  unfold prescribedCode label
  rw [ambientWidth_exact]

end
end HaltingLCS.NativeActualRootCodeEq

#print axioms HaltingLCS.NativeActualRootCodeEq.actual_root_code
