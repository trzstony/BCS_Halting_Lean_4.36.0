import NativeActualPairedOccurrences

/-! Connect a local projection of the actually selected comparison
model to the exact emitted root, and then to the checked whole
compiler. Every equality here concerns the same emitted payload. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option profiler true
set_option maxHeartbeats 200000
set_option maxRecDepth 4500
namespace HaltingLCS.NativeActualPairedProjectionJoin

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets (RawInput)
open NativeActualPairedInputs
open NativeActualPairedCoordinates (root_identify_eq)
open NativeActualRootHonestLinear (label)
open NativeStableRootCode (Model)
open NativeActualPairedOccurrences (shapedPacket occurrenceGen occurrenceGen_raw
  occurrenceGen_completed)
open NativeActualPairedRootCode (packetLabels pairedRootPacket FourierOccurrences
  pairedInputTag map_relabel_cancel)
open NativeHaltingLCSSpecification (RuntimeEvidence pairedLiteralLaw)
open NativeBasisParametricJoint
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)
open NativeCompleteHonestCatalogue (data emit)
open NativeCodeFourierTickets (forTable)
open NativeCodeScopedTags (identify)
open NativeCVYOccurrenceLaw (mass)
open NativeGeneralComparison (Cover)
open NativeRootKernelChecks (compileInput)

noncomputable section

attribute [local irreducible] rootInput pairedRootPacket
  NativeCompleteHonestCatalogue.data NativeCompleteHonestCatalogue.emit
  NativeReadyFourierOccurrences.packet NativeKernelCompletePacketRuntime.packets compileInput
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "I" => rootInput eq es p q
local notation "X" => data I
local notation "P₀" => pairedRootPacket eq es p q
local notation "S₀" => shapedPacket eq es p q
variable (root : ∀ q : Root manuscriptRank manuscriptRank_gt,
  Model (label (rootInput eq es p q)) (μroot eq es p q))
local notation "M₀" => root q
local notation "ps" => NativeKernelCompletePacketRuntime.packets (compileInput I)

set_option genInjectivity false in
structure ReadyProjection where
  fallback : Fin (emit X).1.length
  extra : Nonempty (ExtraIndex (packetLabels S₀))
  cover : ∀ t ∈ ps, Cover X t
  positive : ∀ t ∈ ps, 0 < NativeRootMassArithmetic.value t.2.2.2
  total : ((forTable ps).map (fun t => mass t.2)).sum = 1
  equiv : Generator (packetLabels S₀) ≃ (M₀).Gen
  law : (M₀).relatorLaw =
    ((NativeReadyFourierOccurrences.occurrences (P₀).1 X ps fallback extra cover positive total).completed S₀).map
      (List.map (fun a => (equiv a.1,a.2)))
  rawName : ∀ i : Fin (NativeRootKernelChecks.labels I).length,
    NativeCodeExtras.genOf (S₀).2.2.1 (equiv.symm ((M₀).designated i)) =
      identify ((emit X).1,pairedInputTag i.val)


end
end HaltingLCS.NativeActualPairedProjectionJoin
