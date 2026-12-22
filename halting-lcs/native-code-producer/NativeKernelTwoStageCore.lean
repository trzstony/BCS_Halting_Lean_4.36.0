import NativeKernelBranchRows
import NativeKernelResources
import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelSizeWidths

/-! Transfer the mathematical resource bounds to the exact native field
orders, branch widths, and dense namespace. The only geometric input to
the namespace identity is the ordered outer draw equivalence and its
checked slot-width equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 240000
set_option exponentiation.threshold 4096

namespace HaltingLCS.NativeKernelTwoStageResources

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView HaltingLCSKernelCurveCorrection
open CVY Tuple
open HaltingLCSKernelSampler.Chosen
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeKernelResources
open HaltingLCS.NativeKernelBranchRows
open scoped BigOperators

attribute [local irreducible] shortWidthFactor

noncomputable section

abbrev order (n : ℕ) : ℕ := fieldOrder (kernelTarget n)

theorem same_order (n : ℕ) : order n = Fintype.card (Field n) := actual_order n

def branch {n : ℕ} (r : Tests n) : Fin 3 :=
  match r with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def slotWidth (n : ℕ) (b : Fin 3) : ℕ :=
  let q := order n
  match b with
  | 0 => q*q
  | 1 => (q-partialSize n)*q
  | 2 => (q-1)*q+(q-1)*q

/-- Exact widths, including the repeated input half of the link. -/
theorem slotWidth_exact {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n) :
    slotWidth n (branch r) = (views C).width r := by
  change _ = Fintype.card
    (Slots (B := Field n) (concrete C).nodes (concrete C).linkNode r)
  rcases r with l | ⟨j,w⟩ | ⟨j,w⟩
  · change order n * order n = Fintype.card (l.val × Field n)
    rw [same_order,Fintype.card_prod,
      Fintype.card_congr (RecoveryLineExtension.parameterEquiv l).symm]
  · change (order n-partialSize n)*order n =
      Fintype.card (Slot (B := Field n) (concrete C).nodes)
    rw [same_order,partialSize_exact,Fintype.card_prod,Fintype.card_coe,
      ProjectionPCPCurves.card_outside _ (concrete C).nodes.injective]
  · change (order n-1)*order n+(order n-1)*order n =
      Fintype.card (Slot (B := Field n) (concrete C).linkNode ⊕
        Slot (B := Field n) (concrete C).linkNode)
    rw [same_order,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      ProjectionPCPCurves.card_outside _ (concrete C).link_injective]

/-- At the actual outer length the second native tester has the same
ordered slot count as the manuscript two-stage tester. -/
theorem innerSlotWidth_exact {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n)
    (s : Tests ((views C).width r)) :
    slotWidth (slotWidth n (branch r)) (branch s) = (shortViews C).width ⟨r,s⟩ := by
  rw [slotWidth_exact C r]
  exact slotWidth_exact ((views C).legal r) s

theorem innerSlotWidth_le {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n)
    (s : Tests ((views C).width r)) :
    slotWidth (slotWidth n (branch r)) (branch s) ≤ shortWidthFactor * gridSide n := by
  rw [innerSlotWidth_exact C r s]
  exact shortWidth_logarithmic C ⟨r,s⟩

private def exampleTest (n : ℕ) (hn : 0 < n) (b : Fin 3) : Tests n :=
  match b with
  | 0 => .inl (Classical.choice (LocalVerifierSampler.line_nonempty (F := Field n) (by omega)))
  | 1 => .inr (.inl (0,0))
  | 2 => .inr (.inr (⟨0,hn⟩,0))

private theorem exampleTest_branch (n : ℕ) (hn : 0 < n) (b : Fin 3) :
    branch (exampleTest n hn b) = b := by fin_cases b <;> rfl

/-- Numeric version: any emitted branch width followed by any emitted
second-layer branch width obeys the same logarithmic bound. No geometric
query witness needs to be supplied to apply it. -/
theorem innerSlotWidth_numeric {n : ℕ} (hn : 0 < n) (i j : Fin 3) :
    slotWidth (slotWidth n i) j ≤ shortWidthFactor * gridSide n := by
  let C : Submodule Bit (Word n) := ⊥
  let r := exampleTest n hn i
  have hr : branch r = i := exampleTest_branch n hn i
  let s := exampleTest ((views C).width r) ((views C).positive r) j
  have hs : branch s = j := exampleTest_branch ((views C).width r) ((views C).positive r) j
  simpa only [hr,hs] using innerSlotWidth_le C r s

theorem slotWidth_pos {n : ℕ} (hn : 0 < n) (b : Fin 3) : 0 < slotWidth n b := by
  let C : Submodule Bit (Word n) := ⊥
  let r := exampleTest n hn b
  have hr : branch r = b := exampleTest_branch n hn b
  rw [← hr,slotWidth_exact C r]
  exact (views C).positive r

/-- The actual second-stage field search uses its own exact first-layer
width. Its unary budget is bounded by a fixed power of the original size. -/
theorem innerKernelBudget_le {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n) :
    budget (slotWidth n (branch r)) ≤ sizeBase n ^ 1520 := by
  rw [slotWidth_exact C r,NativeKernelResources.budget]
  simpa only [← pow_mul] using Nat.pow_le_pow_left (inner_base_le C r) 80

theorem innerKernelBudget_numeric {n : ℕ} (hn : 0 < n) (b : Fin 3) :
    budget (slotWidth n b) ≤ sizeBase n ^ 1520 := by
  let C : Submodule Bit (Word n) := ⊥
  let r := exampleTest n hn b
  have hr : branch r = b := exampleTest_branch n hn b
  simpa only [hr] using innerKernelBudget_le C r

theorem outerKernel_admits (n d : ℕ) (hd : d ≤ kernelM n+kernelM n+2) :
    2 ^ (fieldWidth (kernelTarget n)*d) ≤ budget n := admits n d hd

theorem innerKernel_admits {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n) (d : ℕ)
    (hd : d ≤ kernelM (slotWidth n (branch r))+kernelM (slotWidth n (branch r))+2) :
    2 ^ (fieldWidth (kernelTarget (slotWidth n (branch r)))*d) ≤ sizeBase n ^ 1520 :=
  (admits (slotWidth n (branch r)) d hd).trans (innerKernelBudget_le C r)

def auxCount (n : ℕ) : ℕ :=
  2 ^ (fieldWidth (kernelTarget n)*(kernelM n+kernelM n+2))

theorem auxCount_exact (n : ℕ) : auxCount n = Fintype.card (Aux n) := by
  unfold auxCount
  change _ = Fintype.card (Pt (Field n) (gridDimension n+gridDimension n+1) × Field n)
  rw [Fintype.card_prod,Fintype.card_pi_const,← pow_succ,pow_mul]
  change order n ^ (kernelM n+kernelM n+2) = Fintype.card (Field n) ^ _
  rw [same_order]
  rfl

theorem globalCount_exact (n : ℕ) : n+auxCount n = Fintype.card (Names n) := by
  change _ = Fintype.card (Fin n ⊕ Aux n)
  rw [Fintype.card_sum,Fintype.card_fin,auxCount_exact]

/-- This is literally the prefix allocation: the first table includes the
original inputs, and each inner block includes its auxiliary proof names
only. The width list is left in its original occurrence order. -/
def denseCount (n : ℕ) (outerWidths : List ℕ) : ℕ :=
  n + auxCount n + (outerWidths.map auxCount).sum

theorem denseCount_exact {n : ℕ} (C : Submodule Bit (Word n)) (outerWidths : List ℕ)
    (order : Fin outerWidths.length ≃ Tests n)
    (h : ∀ j, outerWidths.get j = (views C).width (order j)) :
    denseCount n outerWidths = Fintype.card (AllNames C) := by
  have hs : (outerWidths.map auxCount).sum = ∑ j : Fin outerWidths.length, auxCount (outerWidths.get j) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have ht : (∑ j, auxCount (outerWidths.get j)) =
      ∑ r : Tests n, Fintype.card (Aux ((views C).width r)) :=
    Fintype.sum_equiv order _ _ (fun j => (congrArg auxCount (h j)).trans (auxCount_exact _))
  calc
    denseCount n outerWidths =
        Fintype.card (Fin (Fintype.card (Names n))) +
          Fintype.card (Σ r : Tests n, Aux ((views C).width r)) :=
      congrArg₂ Nat.add ((globalCount_exact n).trans (Fintype.card_fin _).symm)
        (hs.trans (ht.trans Fintype.card_sigma.symm))
    _ = Fintype.card (AllNames C) := Fintype.card_sum.symm

theorem denseCount_le {n : ℕ} (C : Submodule Bit (Word n)) (outerWidths : List ℕ)
    (order : Fin outerWidths.length ≃ Tests n)
    (h : ∀ j, outerWidths.get j = (views C).width (order j)) :
    denseCount n outerWidths ≤ sizeBase n ^ 1683 :=
  (denseCount_exact C outerWidths order h).le.trans (allNames_card_le C)

end
end HaltingLCS.NativeKernelTwoStageResources

#print axioms HaltingLCS.NativeKernelTwoStageResources.slotWidth_exact
#print axioms HaltingLCS.NativeKernelTwoStageResources.innerSlotWidth_le
#print axioms HaltingLCS.NativeKernelTwoStageResources.innerSlotWidth_numeric
#print axioms HaltingLCS.NativeKernelTwoStageResources.innerKernel_admits
#print axioms HaltingLCS.NativeKernelTwoStageResources.denseCount_exact
