import NativeActualPairedChartJoin
import NativeActualReadyProjectionData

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
open NativeActualPairedChartJoin (runtimeEvidence labelCount_registry installed)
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

variable (R : ReadyProjection eq es p q root)

def genEquiv : Generator (packetLabels P₀) ≃ (M₀).Gen :=
  (occurrenceGen eq es p q).trans R.equiv

def fourier : FourierOccurrences P₀ :=
  NativeActualPairedOccurrences.occurrences eq es p q R.fallback R.extra R.cover R.positive R.total

theorem law_exact :
    (M₀).relatorLaw = ((fourier eq es p q root R).completed P₀).map
      (List.map (fun a => (genEquiv eq es p q root R a.1,a.2))) := by
  rw [fourier, occurrenceGen_completed eq es p q R.fallback R.extra R.cover R.positive R.total]
  exact R.law.trans (map_relabel_cancel _ (occurrenceGen eq es p q) R.equiv).symm

theorem name_exact (i : Fin (NativeRootKernelChecks.labels I).length) :
    NativeCodeExtras.genOf (P₀).2.2.1
      ((genEquiv eq es p q root R).symm ((M₀).designated i)) =
      identify ((P₀).2.1,pairedInputTag i.val) := by
  let a := (genEquiv eq es p q root R).symm ((M₀).designated i)
  have ha : occurrenceGen eq es p q a = R.equiv.symm ((M₀).designated i) :=
    (occurrenceGen eq es p q).apply_symm_apply _
  exact ((occurrenceGen_raw eq es p q a).symm.trans
    ((congrArg (NativeCodeExtras.genOf (S₀).2.2.1) ha).trans (R.rawName i))).trans
    (root_identify_eq eq es p q (pairedInputTag i.val)).symm

private theorem nameAtCast {a b : ℕ} (h : a = b) {T : Type}
    (f : Fin a → T) (g : ℕ → T) (hf : ∀ i, f i = g i.val) (i : Fin b) :
    f (i.cast h.symm) = g i.val :=
  hf (i.cast h.symm)

private theorem name_exact_registry
    (i : Fin ((pairedLiteralLaw eq es p (installed eq es p root)).registry.width q)) :
    NativeCodeExtras.genOf (P₀).2.2.1
      ((genEquiv eq es p q root R).symm
        ((M₀).designated (i.cast (labelCount_registry eq es p root q).symm))) =
      identify ((P₀).2.1,pairedInputTag i.val) :=
  nameAtCast (labelCount_registry eq es p root q)
    (fun j => NativeCodeExtras.genOf (P₀).2.2.1 ((genEquiv eq es p q root R).symm ((M₀).designated j)))
    (fun j => identify ((P₀).2.1,pairedInputTag j))
    (name_exact eq es p q root R) i

def actualEvidence (ready : ∀ q, ReadyProjection eq es p q root) : RuntimeEvidence eq es p :=
  runtimeEvidence eq es p root (fun q => genEquiv eq es p q root (ready q))
    (fun q => fourier eq es p q root (ready q)) (fun q => law_exact eq es p q root (ready q))
    (fun q => name_exact_registry eq es p q root (ready q))

end
end HaltingLCS.NativeActualPairedProjectionJoin

#print axioms HaltingLCS.NativeActualPairedProjectionJoin.actualEvidence
#print axioms HaltingLCS.NativeActualPairedProjectionJoin.law_exact
#print axioms HaltingLCS.NativeActualPairedProjectionJoin.name_exact
