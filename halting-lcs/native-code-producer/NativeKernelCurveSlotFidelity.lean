import NativeKernelCurveSlots
import NativeKernelBranchRows
import NativeKernelOrdinarySlotsExact

/-! The compiled punctured slots are the exact canonical arithmetic
numbering, rather than just a permutation or equality of supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
namespace HaltingLCS.NativeKernelCurveSlotFidelity

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY
open ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeKernelCurveSlots HaltingLCS.NativeKernelBranchRows
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeKernelBitNames HaltingLCS.NativeKernelBranchImagesCore
open HaltingLCS.NativeKernelLineTable (fieldOrderList fieldOrderList_wire)

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq
variable {k d s : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact ((Modulus M).Monic)]
  [Fact ((Modulus M).natDegree = k)]

theorem puncturedProof (n budget : ℕ) (values : Fin s → Fin d → K M) (noise : Fin d → K M)
    (hk : 0 < k) (hb : 2^k ≤ Tuple.nativeLayoutFieldBudget budget)
    (hl : M.get (Fin.last k) = 1) (hs : s ≤ Fintype.card (K M)) :
    proofSlots (actual M n budget values noise) =
      List.ofFn (fun i : Fin ((2^k-s)*2^k) =>
        let v := (puncturedSlots M hs).symm i
        (nameEquiv M n d (.inr (ProjectionPCPCurves.point
          (firstLabels M hs) values noise v.1.val,v.2))).val) := by
  unfold proofSlots ordinaryProof
  rw [points_exact M n budget values noise hk hb hl hs]
  change NativeKernelBitSlots.proofSlots
    ((n,k),((fieldOrderList M).drop s).map _,Cslib.BitString.enumList k) = _
  rw [← fieldOrderList_wire M]
  simp only [NativeKernelBitSlots.proofSlots,NativeKernelBitSlots.atPoint,List.flatMap_map]
  have hp (u b : K M) :
      proof ((n,k),pointWord M (ProjectionPCPCurves.point (firstLabels M hs) values noise u),wire M b)
        = (nameEquiv M n d (.inr (ProjectionPCPCurves.point
            (firstLabels M hs) values noise u,b))).val := proof_exact M n _ _
  simp only [List.map_map,Function.comp_def,hp]
  rw [fieldOrderList_drop_exact M hs]
  simp only [fieldOrderList,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact flatten_product (fun a : Fin (2^k-s) × Fin (2^k) =>
    (nameEquiv M n d (.inr (ProjectionPCPCurves.point
      (firstLabels M hs) values noise ((outsideCode M hs).symm a.1).val,(label M).symm a.2))).val)

theorem ordinaryIndexed (n : ℕ) (l : LocalVerifierSampler.Line (K M) d)
    (hl : M.get (Fin.last k) = 1) :
    NativeKernelOrdinarySlots.slots (NativeKernelOrdinarySlotsExact.nativeInput M n l) =
      List.ofFn (fun i : Fin (2^k*2^k) =>
        let v := (lineSlots M l).symm i
        (nameEquiv M n d (.inr (v.1.val,v.2))).val) := by
  rw [NativeKernelOrdinarySlotsExact.names_exact M n l hl]
  simp only [fieldOrderList,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact flatten_product (fun a : Fin (2^k) × Fin (2^k) =>
    (nameEquiv M n d (.inr (CanonicalVerifierLines.point (label M) l ((label M).symm a.1),
      (label M).symm a.2))).val)

theorem linkFull (n budget : ℕ) (location noise : Fin d → K M) (input : Fin n)
    (hk : 0 < k) (hb : 2^k ≤ Tuple.nativeLayoutFieldBudget budget)
    (hl : M.get (Fin.last k) = 1) (hs : 1 ≤ Fintype.card (K M)) :
    NativeKernelCurveSlots.linkSlots (actual M n budget (fun _ : Fin 1 => location) noise,input.val) =
      List.ofFn (fun i : Fin (((2^k-1)*2^k)+((2^k-1)*2^k)) =>
        match (NativeKernelBranchRows.linkSlots M hs).symm i with
        | .inl v => (nameEquiv M n d (.inr (ProjectionPCPCurves.point
            (firstLabels M hs) (fun _ => location) noise v.1.val,v.2))).val
        | .inr _ => (nameEquiv M n d (.inl input)).val) := by
  change proofSlots (actual M n budget (fun _ : Fin 1 => location) noise) ++
    List.replicate (proofSlots (actual M n budget (fun _ : Fin 1 => location) noise)).length input.val = _
  rw [puncturedProof M n budget _ noise hk hb hl hs,List.ofFn_add]
  simp only [List.length_ofFn]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have hi : (finSumFinEquiv (m := ((2^k-1)*2^k)) (n := ((2^k-1)*2^k))).symm
        (Fin.castLE (Nat.le_add_right _ _) i) = .inl i :=
      finSumFinEquiv_symm_apply_castAdd i
    simp only [NativeKernelBranchRows.linkSlots,Equiv.symm_trans_apply,hi,
      Equiv.sumCongr_symm,Equiv.sumCongr_apply]
    rfl
  · rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext i
    simp only [NativeKernelBranchRows.linkSlots,Equiv.symm_trans_apply,Equiv.sumCongr_symm,
      Equiv.sumCongr_apply,finSumFinEquiv_symm_apply_natAdd,Sum.map_inr,input_name]

end
end HaltingLCS.NativeKernelCurveSlotFidelity

#print axioms HaltingLCS.NativeKernelCurveSlotFidelity.puncturedProof
#print axioms HaltingLCS.NativeKernelCurveSlotFidelity.linkFull

#print axioms HaltingLCS.NativeKernelCurveSlotFidelity.ordinaryIndexed
