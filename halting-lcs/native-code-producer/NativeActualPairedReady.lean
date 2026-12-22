import NativeActualPairedInputs
import NativeActualReadyCoverage
import NativeGeneralComparisonReadyOccurrences

/-! Specialize the actual mask and mass guarantees to the paired root
registry. The only geometric choices are certified outputs of the
actual field-selection routines. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
namespace HaltingLCS.NativeActualPairedReady

open Papers.LowTotalDegree.BCSHalting HaltingLCSCodeNamedPresentation
open NativeActualRootPackets (RawInput)
open NativeActualPairedInputs
open NativeLiteralFiveEmission (manuscriptRank manuscriptRank_gt)
open LiteralTests (Root)
open NativeRootKernelChecks (labels checks compileInput)
open NativeCompleteHonestCatalogue (data emit)
open NativeActualNestedShape (ws outerArity)
open NativeKernelFourierBudget (budget)
open NativeConcreteKernelSetup (Selected)
open NativeCodeFourierTickets (Packet)
open NativeGeneralComparison (Cover readyActiveOrdinal)

noncomputable section
attribute [local irreducible] rootInput labels checks budget ws outerArity
  NativeKernelCompletePacketRuntime.packets compileInput
variable {nq ns : ℕ}
variable (eq : BinaryPairedPrefix.States ≃ Fin nq)
variable (es : BinaryUniversalPrefix.Tape ≃ Fin ns) (p : RawInput)
variable (q : Root manuscriptRank manuscriptRank_gt)

local notation "X" => rootInput eq es p q
local notation "fra" => fractions eq es p q
local notation "n" => (labels X).length
local notation "ps" => NativeKernelCompletePacketRuntime.packets (compileInput X)
variable (S : Selected (labels (rootInput eq es p q)).length)
variable (S' : ∀ i : Fin (ws S (checks (rootInput eq es p q))
  (budget (labels (rootInput eq es p q)).length) (fractions eq es p q)).length,
    Selected (outerArity S (checks (rootInput eq es p q))
      (budget (labels (rootInput eq es p q)).length) (fractions eq es p q) i))

include S S' in
theorem cover (t : Packet) (ht : t ∈ ps) : Cover (data X) t :=
  NativeActualReadyCoverage.ready_cover X S fra S'
    (fractions_exact eq es p q) (labels_pos eq es p q)
    (fun j => (fraction_pos eq es p q j).1) t ht

include S S' in
theorem positive (t : Packet) (ht : t ∈ ps) : 0 < NativeRootMassArithmetic.value t.2.2.2 := by
  obtain ⟨hn,hd⟩ := NativeActualReadyCoverage.ready_packet_positive X S fra S'
    (fractions_exact eq es p q) (fun j => (fraction_pos eq es p q j).1)
    (fun j => (fraction_pos eq es p q j).2) t ht
  unfold NativeRootMassArithmetic.value
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)

theorem designated_mem (i : Fin n) :
    (true,NativeCVYPackets.bobBitID i.val,[true]) ∈ (emit (data X)).1 :=
  NativeActualReadyCoverage.designated_bob X fra (fractions_exact eq es p q)
    (fun j => (fraction_pos eq es p q j).1) i

def firstOrdinal : Fin (emit (data X)).2.2.length :=
  let i : Fin n := ⟨0,labels_pos eq es p q⟩
  readyActiveOrdinal (data X) (true,NativeCVYPackets.bobBitID i.val,[true])
    (designated_mem eq es p q i)

theorem extra_nonempty : Nonempty (ExtraIndex (NativeCodeExtras.labels (emit (data X)).2)) :=
  ⟨.finish (firstOrdinal eq es p q)⟩

end
end HaltingLCS.NativeActualPairedReady

#print axioms HaltingLCS.NativeActualPairedReady.cover
#print axioms HaltingLCS.NativeActualPairedReady.positive
#print axioms HaltingLCS.NativeActualPairedReady.extra_nonempty
