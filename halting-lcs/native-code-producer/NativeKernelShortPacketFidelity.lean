import NativeKernelPacketTable
import NativeKernelEmittedShortWidths
import NativeCodePulledMasks
import NativeLegalCoordinates

/-! Local finite comparison packets for the actual short table. Reading
one slot means precisely a linear functional on the emitted independent
answer basis; the comparison target and Bob mask are each one bit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeKernelShortPacketFidelity

open HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeKernelPacketTable
open HaltingLCS.NativeKernelNestedViews
open HaltingLCS.NativeCodeFourierTickets (Packet packDraw packetWord_exact)
open HaltingLCS.NativeCodeFourierWords (rowOf tag)
open HaltingLCS.NativeLegalCoordinates (linearAnswer slot)
open HaltingLCS.NativeBinarySelection (rowVec rowVec_getElem)
open HaltingLCS.NativeCodePulledMasks (columns)
open HaltingLCS.NativeDetectorFidelity (maskWire)
open HaltingLCS.NativeBinarySelection (bitValue)
open HaltingLCS.NativeRootMassArithmetic (Fraction value)
open Papers.LowTotalDegree.BCSHalting CVY CVYBase HaltingLCSCodeRelations
open scoped BigOperators Matrix

noncomputable section

abbrev rank (v : CoefficientView) := (computeView v).2.2.2.1.length

def slotColumn (v : CoefficientView) (j : ℕ) (i : Fin (rank v)) : ZMod 2 :=
  bitValue (((computeView v).2.2.2.1.get i).getD j false)

def leftMap (v : CoefficientView) (j : ℕ) :
    Bits (Fin (rank v)) →ₗ[ZMod 2] Bits (Fin 1) :=
  LinearMap.pi (fun _ => ∑ i : Fin (rank v), slotColumn v j i • LinearMap.proj i)

def rightMap : Bits (Fin 1) →ₗ[ZMod 2] Bits (Fin 1) := LinearMap.id

theorem leftMap_apply (v : CoefficientView) (j : ℕ) (x : Bits (Fin (rank v))) (i : Fin 1) :
    leftMap v j x i = ∑ a, slotColumn v j a * x a := by
  simp [leftMap,LinearMap.sum_apply]

theorem leftMap_readout (v : CoefficientView) (j : Fin v.2.2.1.length)
    (x : Bits (Fin (rank v))) (i : Fin 1) :
    leftMap v j.val x i = linearAnswer (computeView v).2.2.2.1 v.2.2.1.length x j := by
  rw [leftMap_apply]
  change _ = rowVec (rank v) (slot (computeView v).2.2.2.1 j.val) ⬝ᵥ x
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro a _
  rw [rowVec_getElem (by simp [slot]) a]
  simp only [slotColumn,slot,List.getElem_map,List.get_eq_getElem]

private theorem leftMap_single (v : CoefficientView) (j : ℕ) (i : Fin (rank v)) (a : Fin 1) :
    leftMap v j (Pi.single i 1) a = slotColumn v j i := by
  classical
  rw [leftMap_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

theorem left_columns (v : CoefficientView) (j : ℕ) :
    leftCols (computeView v).2.2.2.1 j = columns (leftMap v j) := by
  unfold columns leftCols
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext a
  change [((computeView v).2.2.2.1.get a).getD j false] =
    List.ofFn (fun i : Fin 1 => Papers.LowTotalDegree.Tuple.nativeFieldBit (leftMap v j (Pi.single a 1) i))
  simp only [leftMap_single,slotColumn,List.ofFn_succ]
  cases ((computeView v).2.2.2.1.get a).getD j false <;> rfl

theorem right_columns : ([[true]] : List (List Bool)) = columns rightMap := by
  decide

theorem packets_length (bobName : ℕ → ℕ) (v : CoefficientView) :
    (makeViewPackets (questionView bobName v)).length = v.2.2.1.length := by
  rw [makeViewPackets,viewPackets_length]
  simp only [computeView,questionView,List.length_map]

def packetAt (bobName : ℕ → ℕ) (v : CoefficientView) (i : Fin v.2.2.1.length) : Packet :=
  ((2*v.2.1+1,bobName (v.2.2.1.get i)),(v.1,1,rank v,1),
    (columns (leftMap v i.val),columns rightMap),
    (v.2.2.2.2.1,v.2.2.2.2.2*(2*v.2.2.1.length)))

theorem packets_at (bobName : ℕ → ℕ) (v : CoefficientView) (i : Fin v.2.2.1.length) :
    (makeViewPackets (questionView bobName v))[i.val]'(by rw [packets_length]; exact i.isLt) =
      packetAt bobName v i := by
  unfold makeViewPackets
  rw [viewPackets_slots _ ⟨i.val, by simp [questionView,computeView]⟩]
  unfold packetAt viewPacket
  have hL : leftCols (NativeLegalLinearImage.imageBasis v.2.2.2.1) i.val =
      columns (leftMap v i.val) := left_columns v i.val
  simp only [right_columns,List.length_map,questionView,computeView,List.getElem_map,List.get_eq_getElem,hL]
  rfl

theorem packet_weight (bobName : ℕ → ℕ) (v : CoefficientView) (i : Fin v.2.2.1.length) :
    value (packetAt bobName v i).2.2.2 = value v.2.2.2.2 / 2 / v.2.2.1.length := by
  simp only [packetAt,value,Nat.cast_mul,Nat.cast_ofNat,div_div,mul_assoc]

theorem word_at (bobName : ℕ → ℕ) (v : CoefficientView) (j : Fin v.2.2.1.length)
    (w : Bits (Fin 1)) (a : Bits (Fin (rank v))) (b : Bits (Fin 1)) (den : ℕ) :
    (packDraw (packetAt bobName v j,((rowOf w,rowOf a,rowOf b),1,den))).1 =
      namedComparisonWord (tag false (2*v.2.1+1))
        (tag true (bobName (v.2.2.1.get j))) (pulledMask (leftMap v j.val) w) a
        (pulledMask rightMap w) b :=
  packetWord_exact _ _ _ _ _ _ _ _ _ _ _

theorem actual_packets_admitted (bobName : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (rows : List (List Bool)) (μ : List Fraction) {p : Packet}
    (hp : p ∈ shortPackets bobName (shortTable
      (n,NativeKernelViews.table ((NativeKernelFourierBudget.budget n,n,rows),μ)))) :
    NativeCodeMaskDraws.admitted p.2.1 := by
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  have hj : j.val < (makeViewPackets (questionView bobName v)).length := j.isLt
  rw [packets_length] at hj
  let i : Fin v.2.2.1.length := ⟨j.val,hj⟩
  change NativeCodeMaskDraws.admitted
    ((makeViewPackets (questionView bobName v))[i.val]'(by rw [packets_length]; exact i.isLt)).2.1
  rw [packets_at bobName v i]
  exact NativeKernelEmittedShortWidths.shortTable_actualMask_admitted n hn rows μ hv

/-- Every local draw produces the complete mask grid. The multiplicity is
the size of the full three-way product, even if two printed words agree. -/
theorem packet_full_count (p : Packet) (h : NativeCodeMaskDraws.admitted p.2.1) :
    (NativeCodeFourierTickets.forPacket p).length = 2 ^ NativeCodeMaskDraws.totalWidth p.2.1 := by
  have h' := (NativeCodeMaskDraws.admitted_iff _).mp h
  rw [NativeCodeFourierTickets.forPacket_exact p h',List.length_map,
    NativeCodeMaskDraws.grid_length h',NativeCodeMaskDraws.denominator_eq]

end
end HaltingLCS.NativeKernelShortPacketFidelity

#print axioms HaltingLCS.NativeKernelShortPacketFidelity.packets_at
#print axioms HaltingLCS.NativeKernelShortPacketFidelity.packet_weight
#print axioms HaltingLCS.NativeKernelShortPacketFidelity.actual_packets_admitted

#print axioms HaltingLCS.NativeKernelShortPacketFidelity.leftMap_readout
#print axioms HaltingLCS.NativeKernelShortPacketFidelity.word_at

#print axioms HaltingLCS.NativeKernelShortPacketFidelity.packet_full_count
