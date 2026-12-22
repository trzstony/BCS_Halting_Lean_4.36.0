import NativeActualNestedMass
import NativeActualShortDenominators
import NativeActualRootHonestLinear
import NativeActualReadyDomain
import NativeGeneralComparisonExposureSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
namespace HaltingLCS.NativeActualReadyKeys

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeRootKernelChecks (labels compileInput checks)
open HaltingLCS.NativeCompleteHonestCatalogue (data)
open HaltingLCS.NativeKernelFourierBudget (budget)
open HaltingLCS.NativeKernelNestedViews (globalCount shortTable)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeActualNestedShape (ws outerArity dense)
open HaltingLCS.NativeActualNestedMass (jointLaw designated cvy_exact_locations)
open HaltingLCS.NativeGeneralComparison (cvyMasses_den_pos emittedDraw_typedKeys)
open HaltingLCS.NativeCVYHonestState (actualGeom)
open HaltingLCS.NativeCVYPackets (expose)
open HaltingLCS.NativeCVYConcreteExposure (realAliceKey realBobKey)
open HaltingLCS.NativeCVYOccurrenceLaw (expectation)

noncomputable section

variable (x : NativeRootKernelChecks.Input)
variable (S : NativeConcreteKernelSetup.Selected ((labels x).length))
variable (μs : Fin ((labels x).length) → Fraction)
variable (S' : ∀ i : Fin (ws S (checks x) (budget ((labels x).length)) μs).length,
  NativeConcreteKernelSetup.Selected (outerArity S (checks x) (budget ((labels x).length)) μs i))
variable (μ : PMF (Fin ((labels x).length)))

local notation "n₀" => (labels x).length
local notation "mat" => checks x
local notation "b₀" => budget n₀
local notation "N₀" => globalCount n₀ + (ws S mat b₀ μs).sum
local notation "VV" => dense S mat b₀ μs S'

theorem points_law (hm : List.ofFn μs = (compileInput x).2)
    (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal) (f : ℕ → ℝ) :
    expectation (NativeActualPacketSplice.points x) f =
      bitRealExpect (mixedLaw VV (jointLaw S mat b₀ μs S' μ) (designated S mat b₀ μs) μ)
        (fun i => f i.val) := by
  have hc : compileInput x = (((n₀,mat),List.ofFn μs) : NativeKernelPacketTable.Input) :=
    Prod.ext rfl hm.symm
  unfold NativeActualPacketSplice.points NativeActualPacketSplice.root
  rw [← NativeActualPacketSplice.data_short x, NativeActualReadyDomain.short_saved x μs hm, hc]
  exact cvy_exact_locations S mat b₀ μs S' μ hwgt f

include S' in
theorem point_denominators (hm : List.ofFn μs = (compileInput x).2)
    (hden : ∀ i, 0 < (μs i).2) (t : NativeCVYDrawOccurrences.PointMass)
    (ht : t ∈ NativeActualPacketSplice.points x) : 0 < t.2.2 := by
  apply cvyMasses_den_pos (compileInput x) (NativeActualPacketSplice.short x) _ _ t ht
  · rw [← hm]
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hden i
  · rw [← NativeActualPacketSplice.data_short x, NativeActualReadyDomain.short_saved x μs hm]
    exact NativeActualShortDenominators.short_den_positive S mat b₀ μs S' hden

variable (P : NativeCVYGeometryExact.Selected (globalCount ((labels x).length) +
  (ws S (checks x) (budget ((labels x).length)) μs).sum))

include S' in
theorem ready_typedKeys (hm : List.ofFn μs = (compileInput x).2)
    (hwgt : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (hden : ∀ i, 0 < (μs i).2) (d : NativeCVYDrawOccurrences.Occurrence)
    (hd : d ∈ (data x).2.1.2) :
    (expose (actualGeom N₀,d.1)).1.1 ∈ Set.range (realAliceKey P) ∧
    (expose (actualGeom N₀,d.1)).1.2 ∈ Set.range (realBobKey P) := by
  have hN : NativeActualPacketSplice.size x = N₀ :=
    (NativeActualPacketSplice.data_size x).symm.trans (NativeActualRootHonestLinear.hWidth x S μs hm)
  rw [NativeActualPacketSplice.data_draws x, hN] at hd
  exact emittedDraw_typedKeys P (NativeActualPacketSplice.points x) _
    (points_law x S μs S' μ hm hwgt) (point_denominators x S μs S' hm hden) d hd

end
end HaltingLCS.NativeActualReadyKeys

#print axioms HaltingLCS.NativeActualReadyKeys.ready_typedKeys
