import NativeGeneralComparisonActualModel
import NativeActualRootCodeEq
import NativeActualReadyDomain
import NativeActualNestedComposition
import NativeActualPacketCoreLaw

/-! Install the comparison model on the actual computed root. All
quantitative/legality inputs come from the actual kernel; the remaining
interface here is literal catalogue coverage. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency true

namespace HaltingLCS.NativeActualRootModel

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeRootKernelChecks (labels checks compileInput)
open HaltingLCS.NativeActualRootHonestLinear
open HaltingLCS.NativeKernelFourierBudget (budget)
open HaltingLCS.NativeKernelNestedViews (globalCount)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeActualNestedShape (ws outerArity dense)
open HaltingLCS.NativeActualNestedEnumeration
open HaltingLCS.NativeActualNestedMass (jointLaw)
open HaltingLCS.NativeCompleteHonestCatalogue (data emit)
open HaltingLCS.NativeGeneralComparison
open HaltingLCS.NativeCVYHonestState (actualGeom)
open HaltingLCS.NativeCVYPackets (expose)
open HaltingLCS.NativeCVYConcreteExposure (realAliceKey realBobKey)
open HaltingLCS.NativeCVYLines (manuscriptFieldBits)
open HaltingLCS.NativeCVYPackets (bobBitID)
open HaltingLCS.NativeConcreteKernel (K)
open HaltingLCS.NativeActualComparisonChart (chart)
open HaltingLCS.NativeCVYDrawTransport (actualReparam)
open HaltingLCS.NativeCVYDenseLocations (concreteLocations)
open HaltingLCS.NativeCVYOccurrenceLaw (expectation)
open HaltingLCSCodeRelations (prescribedCode)
open HaltingLCSKernelSampler (concreteConstant)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
attribute [local irreducible] data labels checks compileInput budget globalCount ws outerArity
  flatAt viewKey jointLaw
  NativeFieldMasks.kernelN NativeFieldMasks.kernelH NativeFieldMasks.kernelM
  NativeFieldMasks.kernelLocations NativeFieldMasks.kernelTarget NativeFieldMasks.fieldWidth
  NativeKernelDrawSemantics.dimension NativeKernelCompletePacketRuntime.packets
  manuscriptFieldBits bitOuterDim bitInnerDim nativeBudget chart actualLeftCode actualRightCode
  typedPacketCore combinedLaw mixedLaw reparamCombined actualReparam concreteLocations

variable (x : NativeRootKernelChecks.Input)
variable (S : NativeConcreteKernelSetup.Selected ((labels x).length))
variable (μs : Fin ((labels x).length) → Fraction)
variable (S' : ∀ i : Fin (ws S (checks x) (budget ((labels x).length)) μs).length,
  NativeConcreteKernelSetup.Selected (outerArity S (checks x) (budget ((labels x).length)) μs i))
variable (μ : PMF (Fin ((labels x).length)))

local notation "n₀" => (labels x).length
local notation "mat" => checks x
local notation "b₀" => budget n₀
local notation "W₀" => ws S mat b₀ μs
local notation "N₀" => globalCount n₀ + (W₀).sum
local notation "VV" => dense S mat b₀ μs S'
local notation "r" => qInput x S μs
local notation "code" => flatAt S mat b₀ μs S'
local notation "tag" => viewKey S mat b₀ μs
local notation "law" => jointLaw S mat b₀ μs S' μ
local notation "test" => NativeKernelCompletePacketRuntime.packets (compileInput x)

variable (P : NativeCVYGeometryExact.Selected (globalCount ((labels x).length) +
  (ws S (checks x) (budget ((labels x).length)) μs).sum))

local notation "M" => P.modulus
local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits N₀) := ⟨P.degree⟩

theorem core_from_actual
    (hm : List.ofFn μs = (compileInput x).2)
    (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (he : 0 < manuscriptFieldBits N₀) (f : PacketCore → ℝ) :
    expectation ((test).map (fun u => (getCore u,u.2.2.2))) f =
      bitRealExpect ((combinedLaw VV law
        (mixedLaw VV law r μ)
        (concreteLocations M) (bitOuterDim_pos N₀) (bitInnerDim_pos N₀)).map
          (reparamCombined (V := VV) M (actualReparam M)))
        (fun t => f (typedPacketCore
          (chart M VV (bitInnerDim N₀) code
            (flat_witness S mat b₀ μs S') (flat_width S mat b₀ μs S') he)
          (actualLeftCode P tag) (actualRightCode P)
          (nativeBudget P VV code t) t)) := by
  have hPackets : compileInput x = (((n₀,mat),List.ofFn μs) : NativeKernelPacketTable.Input) := by
    exact Prod.ext (by simp only [compileInput]) hm.symm
  exact (congrArg (fun a : NativeKernelPacketTable.Input =>
    coreExpectation (NativeKernelCompletePacketRuntime.packets a) f) hPackets).trans
    (NativeActualPacketCoreLaw.actual_packet_core_law S mat μs S' μ P hwgt he f)

#print axioms HaltingLCS.NativeActualRootModel.core_from_actual

private theorem robust_from_actual (hw : ∀ z ∈ labels x, z.length = x.1) :
    Robust VV law (prescribedCode (label x)) μ r (concreteConstant * concreteConstant) := by
  have hInputEq : NativeActualNestedMass.designated S mat b₀ μs = r := by
    funext j
    exact Fin.ext ((NativeActualNestedMass.designated_val S mat b₀ μs j).trans
      (qInput_val x S μs j).symm)
  have hCode := NativeActualRootCodeEq.actual_root_code x hw
  exact Eq.mp (congrArg₂ (fun C i =>
    Robust VV law C μ i (concreteConstant * concreteConstant)) hCode hInputEq)
    (NativeActualNestedComposition.actual_dense_robust S mat b₀ μs S'
      (NativeRootKernelChecks.checks_count x) μ HaltingLCSKernelSampler.Chosen.concreteConstant_nonneg)

private theorem views_from_actual (hm : List.ofFn μs = (compileInput x).2)
    (t : NativeLegalViewPackets.CoefficientView)
    (ht : t ∈ (data x).2.2) : ∃ j, t = code j := by
  rw [NativeActualReadyDomain.short_saved x μs hm, shortTable_exact S mat b₀ μs S'] at ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨_,rfl⟩

def model_from_actual_coverage
    (hm : List.ofFn μs = (compileInput x).2)
    (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (hn : 0 < n₀) (hw : ∀ z ∈ labels x, z.length = x.1)
    (hKeys : ∀ d ∈ (data x).2.1.2,
      (expose (actualGeom N₀,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
      (expose (actualGeom N₀,d.1)).1.2 ∈ Set.range (realBobKey P))
    (hInput : ∀ i : Fin n₀, (true,bobBitID i.val,[true]) ∈ (emit (data x)).1)
    (hCover : ∀ t ∈ test, Cover (data x) t) :
    NativeStableRootCode.Model (n := ambientWidth x) (l := n₀) (label x) μ := by
  have he : 0 < manuscriptFieldBits N₀ := NativeCVYHonestAnswers.actual_width_positive (n := N₀)
  have hIn (i : Fin n₀) : (true,bobBitID (r i).val,[true]) ∈ (emit (data x)).1 := by
    rw [qInput_val]
    exact hInput i
  refine actualModelFromReady (n := N₀) (l := n₀) (R := Σ i, NativeActualNestedShape.innerIndex S mat b₀ μs i)
    P VV tag code (flat_witness S mat b₀ μs S') (flat_width S mat b₀ μs S') he
    (data x) r (label x) μ (g x S μs hm)
    ?_ ?_ law ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ test (nativeBudget P VV code) ?_ ?_
  · exact hg x S μs hm S' hn hw μ
  · exact hEval x S μs hm
  · exact robust_from_actual x S μs S' μ hw
  · exact hWidth x S μs hm
  · exact hTables x S μs hm
  · exact hKeys
  · exact views_from_actual x S μs S' hm
  · exact key_at S mat b₀ μs S'
  · exact NativeActualReadyDomain.ready_nodup x S μs S' hm
  · exact NativeActualReadyDomain.ready_question_budgets x μs hm hn
  · exact hIn
  · exact hCover
  · exact core_from_actual x S μs S' μ P hm hwgt he

end
end HaltingLCS.NativeActualRootModel

#print axioms HaltingLCS.NativeActualRootModel.model_from_actual_coverage
