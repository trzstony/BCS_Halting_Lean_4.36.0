import NativeQuadraticAnalyticSelectedActualSelectedBlockCenter
import Papers.LowTotalDegree.BCSHalting.CornerBasisTransfer

set_option autoImplicit false

namespace HaltingLCS.QuadraticSelected
open Papers.LowTotalDegree.BCSHalting
open CenterPartitionSupport WeightedCutGlobal WeightedPartitionFixed
open WeightedPartitionVarianceSum CornerBasisTransfer

/-- The projection mask and the boundary mask retain the very same
finite coordinate fiber. -/
theorem actual_fiber_mask {X K : Type} [Fintype X] [DecidableEq X] [DecidableEq K]
    (label : X → K) (k : K) :
    CenterPartitionSupport.bits label k = cutBits (fiber label k) := by
  funext x
  simp only [CenterPartitionSupport.bits, cutBits, fiber, Finset.mem_filter, Finset.mem_univ, true_and]

theorem actual_corner_rank_pos {X : Type} [Fintype X] [DecidableEq X]
    {Q : Matrix X X ℂ} (B : CornerCoordinates Q) : 0 < rank B :=
  Fintype.card_pos_iff.mpr B.nonempty

end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actual_fiber_mask
#print axioms HaltingLCS.QuadraticSelected.actual_corner_rank_pos
