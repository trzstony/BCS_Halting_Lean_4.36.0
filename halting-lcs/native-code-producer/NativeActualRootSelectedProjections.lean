import NativeActualRootSelectedModel
import NativeGeneralComparisonActualModelProjections

/-! The selected root model retains the generators, designated names, and
normalized relator law of the catalogue and Fourier occurrences emitted
by the same runtime root input. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000

namespace HaltingLCS.NativeActualRootSelectedProjections

open Papers.LowTotalDegree.BCSHalting
open CVY.Weighted
open HaltingLCSCodeNamedPresentation (Generator ExtraIndex generatorLabel completedLaw)
open HaltingLCS.NativeActualRootSelectedModel (outerSelection innerSelection comparisonSelection model)
open HaltingLCS.NativeActualRootHonestLinear (qInput qInput_val)
open HaltingLCS.NativeActualNestedShape (ws outerArity innerIndex dense)
open HaltingLCS.NativeActualNestedEnumeration (flatAt viewKey flat_witness flat_width)
open HaltingLCS.NativeActualNestedMass (jointLaw)
open HaltingLCS.NativeKernelFourierBudget (budget)
open HaltingLCS.NativeKernelNestedViews (globalCount)
open HaltingLCS.NativeRootKernelChecks (labels checks compileInput)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeCompleteHonestCatalogue (data emit)
open HaltingLCS.NativeKernelCompletePacketRuntime (packets)
open HaltingLCS.NativeCVYPackets (bobBitID)
open HaltingLCS.NativeCodeFourierTickets (forTable)
open HaltingLCS.NativeCVYOccurrenceLaw (mass)
open HaltingLCS.NativeCodeScopedTags (identify)
open HaltingLCS.NativeGeneralComparison

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
attribute [local irreducible] data labels checks compileInput budget globalCount ws outerArity flatAt viewKey
  jointLaw packets NativeFieldMasks.kernelN NativeFieldMasks.kernelH NativeFieldMasks.kernelM
  NativeFieldMasks.kernelLocations NativeFieldMasks.kernelTarget NativeFieldMasks.fieldWidth
  NativeKernelDrawSemantics.dimension outerSelection innerSelection comparisonSelection

variable (x : NativeRootKernelChecks.Input)
variable (μs : Fin (labels x).length → Fraction)
variable (μ : PMF (Fin (labels x).length))
variable (hm : List.ofFn μs = (compileInput x).2)
variable (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
variable (hn : 0 < (labels x).length) (hw : ∀ z ∈ labels x, z.length = x.1)
variable (hnum : ∀ j, 0 < (μs j).1) (hden : ∀ j, 0 < (μs j).2)

local notation "n₀" => (labels x).length
local notation "S₀" => outerSelection x
local notation "S₁" => innerSelection x μs
local notation "P₀" => comparisonSelection x μs
local notation "B₀" => budget n₀
local notation "A₀" => checks x
local notation "N₀" => globalCount n₀ + (ws S₀ A₀ B₀ μs).sum
local notation "p₀" => jointLaw S₀ A₀ B₀ μs S₁ μ
local notation "V₀" => dense S₀ A₀ B₀ μs S₁
local notation "v₀" => flatAt S₀ A₀ B₀ μs S₁
local notation "r₀" => qInput x S₀ μs
local notation "M₀" => model x μs μ hm hwgt hn hw hnum hden
local notation "ps" => packets (compileInput x)
local notation "c₀" => (emit (data x)).1
local notation "E₀" => (emit (data x)).2
local notation "L₀" => NativeCodeExtras.labels E₀
local notation "tag" i => (true,bobBitID (r₀ i).val,[true])

def designatedOrdinal (i : Fin n₀) : Fin (E₀).2.length :=
  readyActiveOrdinal (data x) (tag i)
    (NativeActualReadyCoverage.qInput_bob x S₀ μs hm hnum i)

local notation "ord" i => designatedOrdinal x μs hm hnum i
local notation "fallback" => (ord (μ.support_nonempty.choose)).cast (readyCatalogueLengths (data x))

def genEquiv : Generator L₀ ≃ (M₀).Gen :=
  Equiv.refl _

local notation "G₀" => genEquiv x μs μ hm hwgt hn hw hnum hden

theorem label (a : Generator L₀) :
    (M₀).label (G₀ a) = generatorLabel L₀ a := rfl

theorem designated (i : Fin n₀) :
    G₀ (.original (ord i)) = (M₀).designated i := rfl

theorem designated_raw (i : Fin n₀) :
    NativeCodeExtras.genOf E₀ ((G₀).symm ((M₀).designated i)) =
      identify (c₀,(true,bobBitID i.val,[true])) := by
  rw [← designated x μs μ hm hwgt hn hw hnum hden i, Equiv.symm_apply_apply]
  calc
    _ = identify (c₀,tag i) :=
      readyActiveOrdinal_raw (data x) (tag i)
        (NativeActualReadyCoverage.qInput_bob x S₀ μs hm hnum i)
    _ = _ := congrArg (fun j => identify (c₀,(true,bobBitID j,[true]))) (qInput_val x S₀ μs i)

include hm hwgt hn hnum in
theorem ticketTotal : ((forTable ps).map (fun a => mass a.2)).sum = 1 := by
  have he := NativeCVYHonestAnswers.actual_width_positive (n := N₀)
  refine readyModel_ticketTotal
    (n := N₀) (l := n₀) (R := Σ i, innerIndex S₀ A₀ B₀ μs i)
    P₀ V₀ (viewKey S₀ A₀ B₀ μs) v₀ (flat_witness S₀ A₀ B₀ μs S₁)
    (flat_width S₀ A₀ B₀ μs S₁) he (data x) r₀ μ p₀ ps (nativeBudget P₀ V₀ v₀) ?_ ?_
  · exact NativeActualReadyCoverage.ready_cover x S₀ μs S₁ hm hn hnum
  · exact NativeActualRootModel.core_from_actual x S₀ μs S₁ μ P₀ hm hwgt he

local notation "hTotal" => ticketTotal x μs μ hm hwgt hn hnum

private theorem renameWord_id (A : Type) :
    renameWord (id : A → A) = id := by
  funext w
  unfold renameWord
  change w.map (fun a => (a.1,a.2)) = w
  exact List.map_id w

theorem relatorLaw :
    letI : Nonempty (ExtraIndex L₀) := ⟨.finish (ord (μ.support_nonempty.choose))⟩
    (M₀).relatorLaw =
      (completedLaw L₀ ((ticketLaw (forTable ps) hTotal).map
        (readyOccurrenceWord (data x) ps fallback))).map (renameWord G₀) := by
  let _ : Nonempty (ExtraIndex L₀) := ⟨.finish (ord (μ.support_nonempty.choose))⟩
  let L := completedLaw L₀ ((ticketLaw (forTable ps) hTotal).map
    (readyOccurrenceWord (data x) ps fallback))
  change L = L.map (renameWord (id : Generator L₀ → Generator L₀))
  rw [renameWord_id, PMF.map_id]

end
end HaltingLCS.NativeActualRootSelectedProjections

#print axioms HaltingLCS.NativeActualRootSelectedProjections.genEquiv
#print axioms HaltingLCS.NativeActualRootSelectedProjections.label
#print axioms HaltingLCS.NativeActualRootSelectedProjections.designated
#print axioms HaltingLCS.NativeActualRootSelectedProjections.designated_raw
#print axioms HaltingLCS.NativeActualRootSelectedProjections.ticketTotal
#print axioms HaltingLCS.NativeActualRootSelectedProjections.relatorLaw
