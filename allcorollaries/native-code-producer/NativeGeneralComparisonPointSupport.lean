import NativeKernelPacketTable

/-! Positive short occurrence weights produce positive CVY pointed
tickets at every ordered slot, including repeated dense Bob names. -/
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace HaltingLCS.NativeGeneralComparison

open NativeKernelPacketTable (Input cvyMasses massInputs)
open NativeViewSlotLaw (BitTicket halfInput halfSlots mixture)
open NativeLegalViewPackets (CoefficientView)

def shortSlotTicket (v : CoefficientView) (i : Fin v.2.2.1.length) : BitTicket :=
  (v.2.2.1.get i,(v.2.2.2.2.1,2*v.2.2.1.length*v.2.2.2.2.2))

theorem shortSlotTicket_mem (x : Input) (vs : List CoefficientView)
    (v : CoefficientView) (hv : v ∈ vs) (i : Fin v.2.2.1.length) :
    shortSlotTicket v i ∈ cvyMasses (x,vs) := by
  unfold cvyMasses mixture
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(v.2.2.1,v.2.2.2.2),List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨v.2.2.1.get i,List.get_mem ..,rfl⟩

theorem inputTicket_mem (x : Input) (vs : List CoefficientView) (u : BitTicket)
    (hu : u ∈ NativeKernelDraws.weightedNames x.2) : halfInput u ∈ cvyMasses (x,vs) :=
  List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)

theorem cvyMasses_den_pos (x : Input) (vs : List CoefficientView)
    (hInput : ∀ u ∈ x.2, 0 < u.2)
    (hViews : ∀ v ∈ vs, 0 < v.2.2.2.2.2)
    (u : BitTicket) (hu : u ∈ cvyMasses (x,vs)) : 0 < u.2.2 := by
  change u ∈ (NativeKernelDraws.weightedNames x.2).map halfInput ++
    (vs.map (fun v => (v.2.2.1,v.2.2.2.2))).flatMap halfSlots at hu
  rcases List.mem_append.mp hu with hi | hflat
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact Nat.mul_pos (by decide) (hInput a.1 (List.fst_mem_of_mem_zipIdx ha))
  · obtain ⟨a,ha,hu⟩ := List.mem_flatMap.mp hflat
    obtain ⟨v,hmemv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    exact Nat.mul_pos (Nat.mul_pos (by decide) (List.length_pos_of_mem hb)) (hViews v hmemv)

end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.shortSlotTicket_mem
#print axioms HaltingLCS.NativeGeneralComparison.cvyMasses_den_pos
