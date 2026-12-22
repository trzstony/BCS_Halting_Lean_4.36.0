import NativeKernelTwoStageCore
import NativeKernelViews

/-! Arithmetic slot widths require only list lengths. No admissibility
predicate on the numeric draw payload or slot comparison across fields
is needed to count the actual emitted namespace. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedTactic false

namespace HaltingLCS.NativeKernelEmittedWidths

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open HaltingLCSKernelSampler HaltingLCSKernelSampler.Chosen HaltingLCSCodeView
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeKernelCurveInputs
open HaltingLCS.NativeKernelResources (actual_order)
open HaltingLCS.NativeKernelTwoStageResources (slotWidth order)
open HaltingLCS.NativePartialNodes (nodes tableNodes substituteNodes)
open HaltingLCS.NativeKernelBranchRows (partialSize)

private theorem fieldWords_length (n : ℕ) : (fieldWords n).length = order n := by
  change ((fieldSetup (kernelTarget n)).2.2).length = 2 ^ fieldWidth (kernelTarget n)
  rw [fieldSetup_alphabet_exact,Cslib.BitString.length_enumList]

private theorem fieldCapacities (n : ℕ) :
    kernelH n ≤ order n ∧ kernelM n + 2 ≤ order n := by
  have hm : 0 < kernelM n := gridDimension_pos n
  have hq : kernelTarget n ≤ order n := (le_max_right 2 _).trans (target_le_order _)
  have hloc : kernelH n ≤ kernelLocations n + 1 := by
    calc
      _ ≤ kernelH n + 1 := Nat.le_succ _
      _ ≤ kernelM n * (kernelH n+1) := Nat.le_mul_of_pos_left _ hm
      _ ≤ kernelLocations n+1 := by unfold kernelLocations; omega
  have hleft : kernelH n ≤ 8 * (kernelLocations n+1) * (kernelDegree n+1) := by
    calc
      _ ≤ kernelLocations n+1 := hloc
      _ ≤ 8 * (kernelLocations n+1) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hright : kernelM n + 2 ≤ 8 * (2*kernelM n+2) * (kernelDegree n+1)^2 := by
    calc
      _ ≤ 2*kernelM n+2 := by omega
      _ ≤ 8*(2*kernelM n+2) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  exact ⟨(hleft.trans (le_max_left ..)).trans hq,(hright.trans (le_max_right ..)).trans hq⟩

theorem partialValues_length (n j : ℕ) :
    (partialValues (n,j)).length = partialSize n := by
  have hc := fieldCapacities n
  have ht : kernelM n + 1 ≤ order n - 1 := by omega
  have hp : (partialPoint (n,j)).length = kernelM n + kernelM n := by
    simp only [partialPoint,NativeKernelBitNames.uncode,ProjectionPCPFieldBitNativeChunks.chunks,
      List.length_map,List.length_range]
  have htab : ((fieldWords n).drop 1 |>.take (kernelM n+1)).length = kernelM n+1 := by
    rw [List.length_take,List.length_drop,fieldWords_length,min_eq_left ht]
  have hgrid : ((fieldWords n).take (kernelH n)).length = kernelH n := by
    rw [List.length_take,fieldWords_length,min_eq_left hc.1]
  have hcoord : ((partialPoint (n,j)).drop (kernelM n)).length = kernelM n := by
    rw [List.length_drop,hp]
    omega
  change (nodes (partialNodeInput (n,j))).length = _
  simp only [nodes,List.length_append,List.length_singleton, tableNodes,substituteNodes,
    List.length_flatMap,List.length_map]
  change 1 + ((fieldWords n).drop 1 |>.take (kernelM n+1)).length +
      ((List.range ((partialPoint (n,j)).drop (kernelM n)).length).map
        (fun _ => ((fieldWords n).take (kernelH n)).length)).sum = _
  rw [htab,hcoord,hgrid,List.map_const',List.length_range,List.sum_replicate_nat,
    partialSize]
  omega

theorem ordinarySlots_length (x : NativeKernelViews.Input) :
    (NativeKernelOrdinarySlots.slots (NativeKernelViews.lineCore x)).length =
      slotWidth (NativeKernelViews.n x) 0 := by
  rw [NativeKernelOrdinarySlots.slots,NativeKernelBitSlots.proofSlots_length]
  simp only [NativeKernelOrdinarySlots.pointsAt,
    ProjectionPCPFieldBitNativeAffine.affineParameters,List.length_map]
  change (fieldWords (NativeKernelViews.n x)).length *
    (fieldWords (NativeKernelViews.n x)).length = _
  rw [fieldWords_length]
  rfl

theorem partialSlots_length (x : DrawData) :
    (partialSlots x).length = slotWidth x.1 1 := by
  rw [partialSlots,NativeKernelCurveSlots.proofSlots,NativeKernelBitSlots.proofSlots_length]
  simp only [NativeKernelCurveSlots.ordinaryProof,NativeKernelCurveSlots.pointsAt,
    NativeKernelCurveSlots.nodeCount,List.length_map,List.length_drop]
  change ((fieldWords x.1).length - (partialValues (x.1,x.2.1)).length) *
    (fieldWords x.1).length = _
  rw [partialValues_length,fieldWords_length]
  rfl

theorem linkSlots_length (x : DrawData) :
    (linkSlots x).length = slotWidth x.1 2 := by
  rw [linkSlots,NativeKernelCurveSlots.linkSlots,NativeKernelBitSlots.linkSlots_length]
  simp only [NativeKernelCurveSlots.ordinaryProof,NativeKernelCurveSlots.pointsAt,
    NativeKernelCurveSlots.nodeCount,List.length_map,List.length_drop]
  change 2 * ((fieldWords x.1).length - 1) * (fieldWords x.1).length = _
  rw [fieldWords_length]
  change 2 * (order x.1 - 1) * order x.1 =
    (order x.1 - 1) * order x.1 + (order x.1 - 1) * order x.1
  ring

attribute [local irreducible] NativeKernelOrdinarySlots.slots partialSlots linkSlots
  NativeKernelViews.lineCore slotWidth

theorem makeView_width (b : Fin 3) (x : NativeKernelViews.Input) :
    (NativeKernelViews.makeView b x).2.2.1.length = slotWidth x.1.2.1 b := by
  rcases b with ⟨b,hb⟩
  have he : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases he with rfl | rfl | rfl
  · change (NativeKernelOrdinarySlots.slots (NativeKernelViews.lineCore x)).length = slotWidth (NativeKernelViews.n x) 0
    exact ordinarySlots_length x
  · change (partialSlots (NativeKernelViews.noiseDraw x)).length = slotWidth (NativeKernelViews.noiseDraw x).1 1
    exact partialSlots_length (NativeKernelViews.noiseDraw x)
  · change (linkSlots (NativeKernelViews.noiseDraw x)).length = slotWidth (NativeKernelViews.noiseDraw x).1 2
    exact linkSlots_length (NativeKernelViews.noiseDraw x)

attribute [local semireducible] slotWidth

private theorem length_cells {A B C : Type} (xs : List A) (ys : List B) (f : A → B → C) :
    (xs.flatMap (fun a => ys.map (f a))).length = xs.length * ys.length := by
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem ordinaryMatrix_width (n : ℕ) :
    (NativeKernelLineTable.kernelMatrix n).length = slotWidth n 0 := by
  unfold NativeKernelLineTable.kernelMatrix NativeKernelLineTable.native NativeKernelLineTable.rows
  rw [length_cells]
  change (fieldWords n).length * (fieldWords n).length = _
  rw [fieldWords_length]
  rfl

theorem partialMatrix_width (n : ℕ) :
    (NativeKernelBranchRows.partialReadout n).length = slotWidth n 1 := by
  unfold NativeKernelBranchRows.partialReadout NativeKernelBranchRows.puncturedRows
  rw [length_cells,List.length_drop]
  change ((fieldWords n).length - partialSize n) * (fieldWords n).length = _
  rw [fieldWords_length]
  rfl

theorem linkMatrix_width (n : ℕ) :
    (NativeKernelLinkTable.kernelLinkMatrix n).length = slotWidth n 2 := by
  unfold NativeKernelLinkTable.kernelLinkMatrix NativeKernelLinkTable.linkRows
  simp only [List.length_append,List.length_map]
  unfold NativeKernelLinkTable.proofRows
  rw [length_cells,List.length_drop]
  change ((fieldWords n).length-1)*(fieldWords n).length +
    ((fieldWords n).length-1)*(fieldWords n).length = _
  rw [fieldWords_length]
  rfl

attribute [local irreducible] NativeKernelLineTable.kernelMatrix
  NativeKernelBranchRows.partialReadout NativeKernelLinkTable.kernelLinkMatrix
  NativeKernelPartialMatrix.constraintMatrix NativeKernelViews.partialCore slotWidth

theorem makeView_readout_width (b : Fin 3) (x : NativeKernelViews.Input) :
    (NativeKernelViews.makeView b x).2.2.2.1.2.2.length =
      (NativeKernelViews.makeView b x).2.2.1.length := by
  rw [makeView_width]
  rcases b with ⟨b,hb⟩
  have he : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases he with rfl | rfl | rfl
  · change (NativeKernelLineTable.kernelMatrix x.1.2.1).length = slotWidth x.1.2.1 0
    exact ordinaryMatrix_width x.1.2.1
  · change (NativeKernelBranchRows.partialReadout x.1.2.1).length = slotWidth x.1.2.1 1
    exact partialMatrix_width x.1.2.1
  · change (NativeKernelLinkTable.kernelLinkMatrix x.1.2.1).length = slotWidth x.1.2.1 2
    exact linkMatrix_width x.1.2.1

end HaltingLCS.NativeKernelEmittedWidths

#print axioms HaltingLCS.NativeKernelEmittedWidths.makeView_width

#print axioms HaltingLCS.NativeKernelEmittedWidths.makeView_readout_width
