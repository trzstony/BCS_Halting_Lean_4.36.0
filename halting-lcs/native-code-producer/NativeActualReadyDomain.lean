import NativeActualCatalogueDomain
import NativeActualShortPositive
import NativeActualPacketSplice

/-! Catalogue shape properties on the ready record emitted by the
compiler. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
namespace HaltingLCS.NativeActualReadyDomain

open HaltingLCS.NativeCompleteHonestCatalogue (data emit questions)
open HaltingLCS.NativeRootKernelChecks (compileInput labels checks)
open HaltingLCS.NativeKernelNestedViews (shortTable)
open HaltingLCS.NativeRootMassArithmetic (Fraction)
open HaltingLCS.NativeKernelFourierBudget (budget)
open Papers.LowTotalDegree.Tuple (nativeLayoutFieldBudget)

noncomputable section
attribute [local irreducible] NativeCompleteHonestCatalogue.data
  NativeKernelViews.table shortTable budget

variable (x : NativeRootKernelChecks.Input)
local notation "n" => (labels x).length

theorem short_saved (μs : Fin n → Fraction) (hμs : List.ofFn μs = (compileInput x).2) :
    (data x).2.2 =
      shortTable (n,NativeKernelViews.table ((budget n,n,checks x),List.ofFn μs)) := by
  rw [hμs,NativeActualPacketSplice.data_short]
  unfold NativeActualPacketSplice.short NativeActualPacketSplice.root
    NativeKernelPacketTable.outer NativeKernelPacketTable.viewsInput compileInput
  rfl

variable (S : NativeConcreteKernelSetup.Selected ((labels x).length))
variable (μs : Fin ((labels x).length) → Fraction)
variable (S' : ∀ i : Fin (NativeActualNestedShape.ws S (checks x) (budget ((labels x).length)) μs).length,
  NativeConcreteKernelSetup.Selected
    (NativeActualNestedShape.outerArity S (checks x) (budget ((labels x).length)) μs i))

include S' in
theorem ready_nodup (hμs : List.ofFn μs = (compileInput x).2) : (emit (data x)).1.Nodup := by
  apply NativeActualCatalogueDomain.emittedCatalogue_nodup
  rw [short_saved x μs hμs]
  exact NativeActualShortPositive.short_keys_nodup S (checks x) (budget n) μs S' _

theorem ready_question_budgets (hμs : List.ofFn μs = (compileInput x).2) (hn : 0 < n) :
    ∀ q ∈ questions (data x), 2 ^ q.2.1 ≤ nativeLayoutFieldBudget q.1 := by
  apply NativeActualCatalogueDomain.catalogue_budgets
  rw [short_saved x μs hμs]
  intro v hv
  exact NativeKernelEmittedShortWidths.shortTable_actualMask_admitted n hn (checks x) (List.ofFn μs) hv

end
end HaltingLCS.NativeActualReadyDomain

#print axioms HaltingLCS.NativeActualReadyDomain.ready_nodup
#print axioms HaltingLCS.NativeActualReadyDomain.ready_question_budgets
