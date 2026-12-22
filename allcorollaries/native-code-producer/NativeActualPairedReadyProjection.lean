import NativeActualReadyProjectionData
import NativeReadyFourierProjection
import NativeActualPairedReady
import NativeActualPairedModels
import NativeActualRootSelectedProjections

/-! Discharge the root projection interface at every actual input
using the selected geometry, exact registry masses and recorded
verifier/catalogue data. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option maxRecDepth 5000
namespace HaltingLCS.NativeActualAllRootEvidence

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets (RawInput)
open NativeActualPairedInputs
open NativeActualPairedModels (rootModel)
open NativeActualRootSelectedModel (outerSelection innerSelection)
open NativeActualPairedProjectionJoin (ReadyProjection)
open NativeActualRootSelectedProjections
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)
open NativeCompleteHonestCatalogue (data emit)
open NativeGeneralComparison (readyCatalogueLengths)
open NativeHaltingLCSSpecification (RuntimeEvidence)

noncomputable section
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "x₀" => rootInput eq es p q
local notation "ms" => fractions eq es p q
local notation "m" => μroot eq es p q
local notation "hm" => fractions_exact eq es p q
local notation "hwgt" => fractions_mass eq es p q
local notation "hn" => labels_pos eq es p q
local notation "hw" => label_width eq es p q
local notation "hp" => fun j => (fraction_pos eq es p q j).1
local notation "hd" => fun j => (fraction_pos eq es p q j).2

def ready : ReadyProjection eq es p q (rootModel eq es p) where
  fallback := (designatedOrdinal x₀ ms hm hp (m).support_nonempty.choose).cast
    (readyCatalogueLengths (data x₀))
  extra := NativeActualPairedReady.extra_nonempty eq es p q
  cover := NativeActualPairedReady.cover eq es p q (outerSelection x₀) (innerSelection x₀ ms)
  positive := NativeActualPairedReady.positive eq es p q (outerSelection x₀) (innerSelection x₀ ms)
  total := ticketTotal x₀ ms m hm hwgt hn hp
  equiv := genEquiv x₀ ms m hm hwgt hn hw hp hd
  law := by
    have h := relatorLaw x₀ ms m hm hwgt hn hw hp hd
    let d := (designatedOrdinal x₀ ms hm hp (m).support_nonempty.choose).cast
      (readyCatalogueLengths (data x₀))
    let e := genEquiv x₀ ms m hm hwgt hn hw hp hd
    have hF := NativeReadyFourierOccurrences.completed_eq
      (NativeActualPairedRootCode.pairedRootPacket eq es p q).1 (data x₀)
      (NativeKernelCompletePacketRuntime.packets (NativeRootKernelChecks.compileInput x₀)) d
      (NativeActualPairedReady.extra_nonempty eq es p q)
      (NativeActualPairedReady.cover eq es p q (outerSelection x₀) (innerSelection x₀ ms))
      (NativeActualPairedReady.positive eq es p q (outerSelection x₀) (innerSelection x₀ ms))
      (ticketTotal x₀ ms m hm hwgt hn hp)
    exact h.trans (congrArg (fun L => L.map (NativeGeneralComparison.renameWord e)) hF).symm
  rawName := designated_raw x₀ ms m hm hwgt hn hw hp hd

end
end HaltingLCS.NativeActualAllRootEvidence

#print axioms HaltingLCS.NativeActualAllRootEvidence.ready
