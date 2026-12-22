import NativeActualNestedMass
import NativeGeneralComparisonEmittedCoreLaw
import NativeKernelCompletePacketRuntime

/-! The runtime packet list, with its actual dense chart labels, has the
typed CVY/short comparison law. This concerns the actual packet emitter,
not a second, analytically defined list. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace HaltingLCS.NativeActualPacketCoreLaw

open Papers.LowTotalDegree.BCSHalting CVY HaltingLCSCodeView
open HaltingLCS.NativeKernelCanonicalTable
open HaltingLCS.NativeActualNestedShape HaltingLCS.NativeActualNestedEnumeration
open HaltingLCS.NativeActualNestedMass
open HaltingLCS.NativeCVYDrawTransport (actualReparam)
open HaltingLCS.NativeCVYDenseLocations (concreteLocations)
open HaltingLCS.NativeActualComparisonChart (chart)
open HaltingLCS.NativeGeneralComparison
open HaltingLCS.NativeKernelNestedViews (globalCount shortTable)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeKernelFourierBudget (budget)
open HaltingLCS.NativeCVYLines (manuscriptFieldBits)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local irreducible] budget NativeKernelViews.table shortTable
  NativeKernelNestedViews.denseNameCount NativeKernelPacketTable.cvyMasses
  NativeCVYDensePackets.densePackets NativeKernelPacketTable.halfCVY
  NativeKernelPacketTable.shortPackets globalCount ws flatAt viewKey jointLaw

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : NativeConcreteKernelSetup.Selected n)
variable (rows : List NativeCoefficientRows.Row) (μs : Fin n → Fraction)

local notation "b" => budget n
local notation "W" => ws S rows b μs
local notation "N" => globalCount n + (W).sum
local notation "x" => (((n,rows),List.ofFn μs) : NativeKernelPacketTable.Input)
local notation "vs" => shortTable (n,NativeKernelViews.table ((b,n,rows),List.ofFn μs))

variable (S' : ∀ i : Fin (ws S rows (budget n) μs).length,
  NativeConcreteKernelSetup.Selected (outerArity S rows (budget n) μs i))
variable (μ : PMF (Fin n))
variable (P : NativeCVYGeometryExact.Selected (globalCount n + (ws S rows (budget n) μs).sum))

local notation "VV" => dense S rows b μs S'
local notation "p" => jointLaw S rows b μs S' μ
local notation "q" => designated S rows b μs
local notation "v" => flatAt S rows b μs S'
local notation "w" => flat_witness S rows b μs S'
local notation "hw" => flat_width S rows b μs S'
local notation "vk" => viewKey S rows b μs
local notation "M" => P.modulus
local notation "AID" => actualLeftCode P vk
local notation "BID" => actualRightCode P

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits N) := ⟨P.degree⟩

private theorem runtime_packets :
    NativeKernelCompletePacketRuntime.packets x =
      (NativeCVYDensePackets.densePackets (N,NativeKernelPacketTable.cvyMasses (x,vs))).map
        NativeKernelPacketTable.halfCVY ++
      NativeKernelPacketTable.shortPackets NativeCVYPackets.bobBitID vs := by
  have hn := output_width S rows b μs
  simp only [NativeKernelCompletePacketRuntime.packets,Function.comp_apply,
    NativeKernelPacketTable.prepare,NativeKernelPacketTable.combine]
  change (NativeCVYDensePackets.densePackets
      (NativeKernelNestedViews.denseNameCount (n,NativeKernelViews.table ((b,n,rows),List.ofFn μs)),
        NativeKernelPacketTable.cvyMasses (x,vs))).map NativeKernelPacketTable.halfCVY ++ _ = _
  have hs : shortTable (NativeKernelPacketTable.outer x) = vs := rfl
  rw [hn,hs]; rfl

theorem actual_packet_core_law
    (_hμ : ∀ i, NativeKernelRealDrawLaw.value (μs i) = (μ i).toReal)
    (he : 0 < manuscriptFieldBits N) (f : PacketCore → ℝ) :
    coreExpectation (NativeKernelCompletePacketRuntime.packets x) f =
      bitRealExpect ((combinedLaw VV p (mixedLaw VV p q μ) (concreteLocations M)
        (bitOuterDim_pos N) (bitInnerDim_pos N)).map
        (reparamCombined (V := VV) M (actualReparam M)))
        (fun t => f (typedPacketCore (chart M VV (bitInnerDim N) v w hw he) AID BID
          (nativeBudget P VV v t) t)) := by
  rw [runtime_packets S rows μs]
  have hvs (f' : NativeLegalViewPackets.CoefficientView → ℝ) :
      NativeCVYOccurrenceLaw.expectation ((vs).map (fun z => (z,z.2.2.2.2))) f' =
        bitRealExpect p (f' ∘ v) := by
    have H' := short_exact_expect S rows b μs S' μ _hμ f'
    simp only [NativeCVYOccurrenceLaw.expectation, NativeNestedOccurrenceLaw.expect,
      NativeCVYOccurrenceLaw.mass, NativeNestedOccurrenceLaw.mass, NativeKernelRealDrawLaw.value,
      List.map_map, Function.comp_def] at H' ⊢
    exact H'
  exact actualPacketCore_expectation P VV vk v w hw he vs _ p (mixedLaw VV p q μ)
    (key_at S rows b μs S') hvs
    (cvy_exact_locations S rows b μs S' μ _hμ) f

end
end HaltingLCS.NativeActualPacketCoreLaw

#print axioms HaltingLCS.NativeActualPacketCoreLaw.actual_packet_core_law
