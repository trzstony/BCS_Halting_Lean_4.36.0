import NativeKernelTwoStageCore
import NativeCodeMaskDraws
import NativeCVYInventory

/-! Transfer the checked resource bounds to the actual kernel and CVY
mask-grid enumerators. Polynomial cap exponents stay symbolic in the
growth lemmas. -/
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

/-- One Alice legal basis and the two one-bit sides; the exponential mask
enumeration is charged to a fixed polynomial in the original width. -/
def shortMaskBudget (n : ℕ) : ℕ := sizeBase n ^ (shortWidthFactor+1)

private theorem fixedBudget_polytime (j : ℕ) :
    ComputableInPolyTime (fun n => sizeBase n ^ j) encUnary encUnary := by
  have hs : ComputableInPolyTime sizeBase encUnary encUnary :=
    (unary_mul' (const 2) kernelN_polytime).of_enc_eq (fun _ => rfl)
  exact (unary_pow j).comp hs

theorem shortMaskBudget_polytime : ComputableInPolyTime shortMaskBudget encUnary encUnary :=
  fixedBudget_polytime (shortWidthFactor+1)

theorem shortMask_admits_of_logBound {n rank : ℕ}
    (hbound : rank ≤ shortWidthFactor * gridSide n) :
    2 ^ (1+rank+1) ≤ shortMaskBudget n := by
  have ha : 2^rank ≤ sizeBase n ^ shortWidthFactor := by
    calc
      _ ≤ 2 ^ (shortWidthFactor*gridSide n) := Nat.pow_le_pow_right (by decide) hbound
      _ = (2^gridSide n)^shortWidthFactor := by rw [← pow_mul,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (cvyTwoPowGridSide_le n) _
  calc
    _ = 4 * 2^rank := by rw [show 1+rank+1 = 2+rank by omega,pow_add]; rfl
    _ ≤ sizeBase n * (sizeBase n ^ shortWidthFactor) := Nat.mul_le_mul (by
      have hn : 16 ≤ scale n := le_max_left .. 
      unfold sizeBase
      omega) ha
    _ = shortMaskBudget n := by rw [shortMaskBudget,pow_succ']

theorem shortMask_admits {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n)
    (s : Tests ((views C).width r)) (rank : ℕ)
    (hr : rank ≤ slotWidth (slotWidth n (branch r)) (branch s)) :
    2 ^ (1+rank+1) ≤ shortMaskBudget n :=
  shortMask_admits_of_logBound (hr.trans (innerSlotWidth_le C r s))

theorem shortMask_numeric {n rank : ℕ} (hn : 0 < n) (i j : Fin 3)
    (hr : rank ≤ slotWidth (slotWidth n i) j) :
    HaltingLCS.NativeCodeMaskDraws.admitted (shortMaskBudget n,1,rank,1) :=
  (HaltingLCS.NativeCodeMaskDraws.admitted_iff _).mpr
    (shortMask_admits_of_logBound (hr.trans (innerSlotWidth_numeric hn i j)))

theorem shortMask_grid_admitted {n : ℕ} (C : Submodule Bit (Word n)) (r : Tests n)
    (s : Tests ((views C).width r)) (rank : ℕ)
    (hr : rank ≤ slotWidth (slotWidth n (branch r)) (branch s)) :
    HaltingLCS.NativeCodeMaskDraws.admitted (shortMaskBudget n,1,rank,1) :=
  (HaltingLCS.NativeCodeMaskDraws.admitted_iff _).mpr (shortMask_admits C r s rank hr)

open HaltingLCS.NativeCVYLines

/-- The CVY field and ambient budgets are admitted at the exact dense
kernel namespace. The actual unary budget is polynomial in the original
input width, not in a possibly sparse upper envelope of labels. -/
theorem cvy_admits_of_bound {n N : ℕ} (hN : N ≤ sizeBase n ^ 1683) (b : Bool) :
    2 ^ manuscriptFieldBits N ≤ nativeLayoutFieldBudget (manuscriptBudget N) ∧
    2 ^ (manuscriptFieldBits N * manuscriptDim (N,b)) ≤
      nativeLayoutFieldBudget (manuscriptBudget N) ∧
    manuscriptBudget N ≤ sizeBase n ^ (1684*792) := by
  have h16 : 16 ≤ sizeBase n := by
    have hscale : 16 ≤ scale n := le_max_left ..
    unfold sizeBase
    omega
  have hpad : bitPaddedCount N ≤ sizeBase n ^ 1683 := by
    unfold bitPaddedCount
    exact max_le (h16.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < sizeBase n) (by decide : 1 ≤ 1683))) hN
  have htwice : 2*bitPaddedCount N ≤ sizeBase n ^ 1684 := by
    rw [show (1684 : ℕ) = 1683+1 by decide,pow_succ']
    exact Nat.mul_le_mul (sizeBase_ge_two n) hpad
  refine ⟨manuscriptScalarBudget_admits (N,b),manuscriptBudget_admits (N,b),?_⟩
  change (2*bitPaddedCount N)^792 ≤ _
  rw [pow_mul]
  exact Nat.pow_le_pow_left htwice _

theorem denseCVY_admits {n : ℕ} (C : Submodule Bit (Word n)) (outerWidths : List ℕ)
    (order : Fin outerWidths.length ≃ Tests n)
    (h : ∀ j, outerWidths.get j = (views C).width (order j)) (b : Bool) :
    let N := denseCount n outerWidths
    2 ^ manuscriptFieldBits N ≤ nativeLayoutFieldBudget (manuscriptBudget N) ∧
    2 ^ (manuscriptFieldBits N * manuscriptDim (N,b)) ≤
      nativeLayoutFieldBudget (manuscriptBudget N) ∧
    manuscriptBudget N ≤ sizeBase n ^ (1684*792) :=
  cvy_admits_of_bound (denseCount_le C outerWidths order h) b

/-- Exact admission for the dimensions of the actual CVY packet:
the scalar tests compare k-bit field words on both sides, while the
direct bit tests compare one-bit words. -/
theorem cvyMask_admits (N : ℕ) (bit : Bool) :
    let k := manuscriptFieldBits N
    let s := manuscriptDim (N,true)
    let t := if bit then 1 else k
    HaltingLCS.NativeCodeMaskDraws.admitted (NativeCVYInventory.maskBudget N,t,(s+1)*k,t) := by
  let k := manuscriptFieldBits N
  let s := manuscriptDim (N,true)
  let t := if bit then 1 else k
  change HaltingLCS.NativeCodeMaskDraws.admitted (NativeCVYInventory.maskBudget N,t,(s+1)*k,t)
  apply (HaltingLCS.NativeCodeMaskDraws.admitted_iff _).mpr
  change 2^(t+(s+1)*k+t) ≤ _
  have htarget : 1 < manuscriptTarget N :=
    (show 1 < bitGridSide N by have := bitGridSide_ge_four N; omega).trans_le (le_max_left ..)
  have hk : 0 < k := Nat.clog_pos (by decide) htarget
  have ht : t ≤ k := by cases bit <;> simp [t,show 1 ≤ k from hk]
  have hw : t+(s+1)*k+t ≤ k*(s+3) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul,mul_comm s k]
    omega
  exact (Nat.pow_le_pow_right (by decide) hw).trans (NativeCVYInventory.scalarWidth_admitted N)

theorem denseCVYMask_admits (n : ℕ) (outerWidths : List ℕ) (bit : Bool) :
    let N := denseCount n outerWidths
    let k := manuscriptFieldBits N
    let s := manuscriptDim (N,true)
    let t := if bit then 1 else k
    HaltingLCS.NativeCodeMaskDraws.admitted (NativeCVYInventory.maskBudget N,t,(s+1)*k,t) :=
  cvyMask_admits (denseCount n outerWidths) bit

private theorem cvyMask_growth (B E u : ℕ) (h16 : 16 ≤ B) (hM : u ≤ B^E) :
    (25600 * (u+1))^4 ≤ B^((4+E)*4) := by
  have hp : 1 ≤ B^E := Nat.one_le_pow _ _ (by omega)
  have hconst : 51200 ≤ B^4 :=
    (show 51200 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left h16 _)
  have hmul : 25600 * (u + 1) ≤ 51200 * B^E := by
    exact (Nat.mul_le_mul_left 25600 (show u + 1 ≤ 2*B^E by omega)).trans_eq
      (by rw [← mul_assoc,show (25600:ℕ) * 2 = 51200 by decide])
  calc
    _ ≤ (51200 * B^E)^4 := Nat.pow_le_pow_left hmul _
    _ ≤ (B^4 * B^E)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hconst) _
    _ = _ := by rw [← pow_add,← pow_mul]

theorem cvyMask_le_of_bound {n N : ℕ} (hN : N ≤ sizeBase n ^ 1683) :
    NativeCVYInventory.maskBudget N ≤ sizeBase n ^ ((4+1684*792)*4) := by
  have h16 : 16 ≤ sizeBase n := by
    have hscale : 16 ≤ scale n := le_max_left ..
    unfold sizeBase
    omega
  have hu := (cvy_admits_of_bound (n := n) (N := N) hN false).2.2
  exact cvyMask_growth (sizeBase n) (1684*792) (manuscriptBudget N) h16 hu


theorem denseCVYMask_le {n : ℕ} (C : Submodule Bit (Word n)) (outerWidths : List ℕ)
    (order : Fin outerWidths.length ≃ Tests n)
    (h : ∀ j, outerWidths.get j = (views C).width (order j)) :
    NativeCVYInventory.maskBudget (denseCount n outerWidths) ≤
      sizeBase n ^ ((4+1684*792)*4) :=
  cvyMask_le_of_bound (denseCount_le C outerWidths order h)

end
end HaltingLCS.NativeKernelTwoStageResources

#print axioms HaltingLCS.NativeKernelTwoStageResources.innerSlotWidth_le
#print axioms HaltingLCS.NativeKernelTwoStageResources.innerKernel_admits
#print axioms HaltingLCS.NativeKernelTwoStageResources.denseCount_exact
#print axioms HaltingLCS.NativeKernelTwoStageResources.shortMask_admits
#print axioms HaltingLCS.NativeKernelTwoStageResources.denseCVY_admits

#print axioms HaltingLCS.NativeKernelTwoStageResources.cvyMask_admits
#print axioms HaltingLCS.NativeKernelTwoStageResources.denseCVYMask_le
