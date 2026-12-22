import NativeActualRootModel
import NativeActualReadyKeys
import NativeActualReadyCoverage

/-! The finite geometry selections are taken for the runtime parameters
themselves. For a valid native root input, all catalogue coverage comes
from the recorded verifier data. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeActualRootSelectedModel

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeRootKernelChecks (labels checks compileInput)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeKernelFourierBudget (budget)
open HaltingLCS.NativeKernelNestedViews (globalCount)
open HaltingLCS.NativeActualNestedShape (ws outerArity)

noncomputable section

attribute [local irreducible] labels checks budget globalCount ws outerArity
  NativeCompleteHonestCatalogue.data NativeFieldMasks.kernelN NativeFieldMasks.kernelH
  NativeFieldMasks.kernelM NativeFieldMasks.kernelLocations NativeFieldMasks.kernelTarget
  NativeFieldMasks.fieldWidth NativeKernelDrawSemantics.dimension

variable (x : NativeRootKernelChecks.Input)
variable (μs : Fin ((labels x).length) → Fraction)
variable (μ : PMF (Fin ((labels x).length)))

def outerSelection : NativeConcreteKernelSetup.Selected (labels x).length :=
  Classical.choice (NativeConcreteKernelSetup.exists_emitted _)

local notation "S₀" => outerSelection x
local notation "W₀" => ws S₀ (checks x) (budget (labels x).length) μs

def innerSelection (i : Fin (ws (outerSelection x) (checks x) (budget (labels x).length) μs).length) :
    NativeConcreteKernelSetup.Selected
      (outerArity S₀ (checks x) (budget (labels x).length) μs i) :=
  Classical.choice (NativeConcreteKernelSetup.exists_emitted _)

def comparisonSelection :
    NativeCVYGeometryExact.Selected (globalCount (labels x).length+(W₀).sum) :=
  Classical.choice (NativeCVYGeometryExact.exists_emitted _)

def model (hm : List.ofFn μs = (compileInput x).2)
    (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (hn : 0 < (labels x).length) (hw : ∀ z ∈ labels x, z.length = x.1)
    (hnum : ∀ j, 0 < (μs j).1) (hden : ∀ j, 0 < (μs j).2) :
    NativeStableRootCode.Model (n := NativeActualRootHonestLinear.ambientWidth x)
      (l := (labels x).length) (NativeActualRootHonestLinear.label x) μ := by
  refine NativeActualRootModel.model_from_actual_coverage x S₀ μs (innerSelection x μs) μ
    (comparisonSelection x μs) hm hwgt hn hw ?_ ?_ ?_
  · exact NativeActualReadyKeys.ready_typedKeys x S₀ μs (innerSelection x μs) μ
      (comparisonSelection x μs) hm hwgt hden
  · exact NativeActualReadyCoverage.designated_bob x μs hm hnum
  · exact NativeActualReadyCoverage.ready_cover x S₀ μs (innerSelection x μs) hm hn hnum

end
end HaltingLCS.NativeActualRootSelectedModel

#print axioms HaltingLCS.NativeActualRootSelectedModel.model
