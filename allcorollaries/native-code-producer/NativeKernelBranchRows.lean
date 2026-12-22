import NativeKernelBranchImagesCore
import NativeKernelLinkTable

/-! Exact row order of the actual ordinary and punctured field readouts.
The native partial branch drops the full prescribed node prefix;
the link branch instead drops just zero and repeats its input row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelBranchRows

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeKernelLinePower HaltingLCS.NativeKernelLineReadout HaltingLCS.NativeKernelLineTable
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup HaltingLCS.NativeConcreteViewLabels
open HaltingLCS.NativeKernelBranchImagesCore HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection
open Tuple CVY HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativeFieldLabel

abbrev PuncturedInput := TableInput × ℕ
def puncturedEncoding : PuncturedInput ↪ List Bool := encPair tableEncoding encUnary

def puncturedRows (p : PuncturedInput) : List Row :=
  (p.1.2.drop p.2).flatMap (fun t => p.1.2.map (fun b => readout (((p.1.1.1,t),p.1.1.2),b)))

theorem puncturedRows_polytime : ComputableInPolyTime puncturedRows puncturedEncoding eRows := by
  let p := fst tableEncoding encUnary
  let o := snd tableEncoding encUnary
  let et := encPair puncturedEncoding encBits
  let left := fst puncturedEncoding encBits
  let elt := snd puncturedEncoding encBits
  let it := fst et encBits
  let b := snd et encBits
  have px := p.comp (left.comp it)
  have hrow : ComputableInPolyTime (fun v : (PuncturedInput × List Bool) × List Bool =>
      readout (((v.1.1.1.1.1,v.1.2),v.1.1.1.1.2),v.2)) (encPair et encBits) encBits :=
    readout_polytime.comp ((((px.fst'.fst').prod (elt.comp it)).prod px.fst'.snd').prod b)
  have hlist : ComputableInPolyTime (fun v : PuncturedInput × List Bool =>
      v.1.1.2.map (fun b => readout (((v.1.1.1.1,v.2),v.1.1.1.2),b))) et eRows :=
    mapWithInput ((p.comp left).snd') hrow
  exact flatMapWithInput (listDropWithInput p.snd' o) hlist

def partialSize (n : ℕ) : ℕ := (2 + kernelM n) + kernelM n * kernelH n

theorem partialSize_polytime : ComputableInPolyTime partialSize encUnary encUnary :=
  unary_add' (unary_add' (const 2) kernelM_polytime) (unary_mul' kernelM_polytime kernelH_polytime)

theorem partialSize_exact (n : ℕ) :
    partialSize n = partialNodeCount (Chosen.gridSide n) (Chosen.gridDimension n) := by
  rw [partialNodeCount_eq]
  unfold partialSize
  change 2 + kernelM n + kernelM n * kernelH n = kernelM n * kernelH n + kernelM n + 2
  omega

def partialDegree (n : ℕ) := kernelDegree n * partialSize n

theorem partialDegree_polytime : ComputableInPolyTime partialDegree encUnary encUnary :=
  unary_mul' kernelDegree_polytime partialSize_polytime

theorem partialDegree_exact (n : ℕ) :
    partialDegree n = honestDegree (Chosen.gridSide n) (Chosen.gridDimension n) *
      partialNodeCount (Chosen.gridSide n) (Chosen.gridDimension n) := by
  rw [partialDegree,partialSize_exact]
  rfl

def partialReadout (n : ℕ) : List Row :=
  puncturedRows (fromSetup (n,partialDegree n),partialSize n)

theorem partialReadout_polytime : ComputableInPolyTime partialReadout encUnary eRows :=
  puncturedRows_polytime.comp ((fromSetup_polytime.comp (id'.prod partialDegree_polytime)).prod partialSize_polytime)

noncomputable section

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

theorem fieldOrderList_drop_exact {s : ℕ} (hs : s ≤ Fintype.card (K M)) :
    (fieldOrderList M).drop s =
      List.ofFn (fun i : Fin (2^k-s) => ((outsideCode M hs).symm i).val) := by
  apply List.ext_getElem (by simp [fieldOrderList])
  intro i h₁ h₂
  simp only [fieldOrderList,List.getElem_drop,List.getElem_ofFn]
  rfl

def puncturedRowList (hk : 0 < k) (d s : ℕ) : List Row :=
  ((fieldOrderList M).drop s).flatMap (fun t => (fieldOrderList M).map (columnRow M hk d t))

theorem puncturedRows_exact (hk : 0 < k) (d s : ℕ) :
    puncturedRows ((((k,residueBoolWord M),d),Cslib.BitString.enumList k),s) =
      puncturedRowList M hk d s := by
  rw [← fieldOrderList_wire M]
  simp only [puncturedRows,puncturedRowList,← List.map_drop,List.map_map,
    Function.comp_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  apply List.map_congr_left
  intro b _
  exact readout_wire_exact M hk d t b

theorem puncturedRowList_indexed (hk : 0 < k) (d : ℕ) {s : ℕ} (hs : s ≤ Fintype.card (K M)) :
    puncturedRowList M hk d s =
      List.ofFn (fun j : Fin ((2^k-s)*2^k) =>
        let x := (puncturedSlots M hs).symm j
        columnRow M hk d x.1.val x.2) := by
  unfold puncturedRowList
  rw [fieldOrderList_drop_exact M hs]
  simp only [fieldOrderList,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact flatten_product (fun a : Fin (2^k-s) × Fin (2^k) =>
    columnRow M hk d ((outsideCode M hs).symm a.1).val ((label M).symm a.2))

theorem ordinaryRowList_indexed (hk : 0 < k) (d : ℕ) {dim : ℕ} (l : Line (K M) dim) :
    (fieldOrderList M).flatMap (fun t => (fieldOrderList M).map (columnRow M hk d t)) =
      List.ofFn (fun j : Fin (2^k*2^k) =>
        let x := (lineSlots M l).symm j
        columnRow M hk d ((canonicalLinePoint M l).symm x.1) x.2) := by
  simp only [fieldOrderList,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [flatten_product (fun a : Fin (2^k) × Fin (2^k) =>
    columnRow M hk d ((label M).symm a.1) ((label M).symm a.2))]
  apply congrArg List.ofFn
  funext j
  change _ = columnRow M hk d
    ((canonicalLinePoint M l).symm ((canonicalLinePoint M l) _)) _
  rw [Equiv.symm_apply_apply]
  rfl

def linkSlots {s : ℕ} (hs : s ≤ Fintype.card (K M)) :
    Slot (B := K M) (firstLabels M hs) ⊕ Slot (B := K M) (firstLabels M hs) ≃
      Fin (((2^k-s)*2^k) + ((2^k-s)*2^k)) :=
  (Equiv.sumCongr (puncturedSlots M hs) (puncturedSlots M hs)).trans finSumFinEquiv

theorem linkRowList_indexed (hk : 0 < k) (d : ℕ) (hs : 1 ≤ Fintype.card (K M)) :
    NativeKernelLinkTable.actualProofRows M hk d ++
      List.replicate (NativeKernelLinkTable.actualProofRows M hk d).length (columnRow M hk d 0 1) =
      List.ofFn (fun j =>
        match (linkSlots M hs).symm j with
        | .inl x => columnRow M hk d x.1.val x.2
        | .inr _ => columnRow M hk d 0 1) := by
  change puncturedRowList M hk d 1 ++
    List.replicate (puncturedRowList M hk d 1).length (columnRow M hk d 0 1) = _
  rw [puncturedRowList_indexed M hk d hs,List.ofFn_add]
  simp only [List.length_ofFn]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have hi : (finSumFinEquiv (m := ((2^k-1)*2^k)) (n := ((2^k-1)*2^k))).symm
        (Fin.castLE (Nat.le_add_right _ _) i) = .inl i :=
      finSumFinEquiv_symm_apply_castAdd i
    simp only [linkSlots,Equiv.symm_trans_apply,hi,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
    rfl
  · rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext i
    simp only [linkSlots,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
      finSumFinEquiv_symm_apply_natAdd,Sum.map_inr]

section Emitted
variable {n : ℕ} (S : Selected n)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = fieldWidth (kernelTarget n)) := ⟨S.degree⟩

theorem partialReadout_exact :
    partialReadout n = puncturedRowList S.modulus (fieldWidth_pos _) (partialDegree n) (partialSize n) := by
  unfold partialReadout fromSetup
  dsimp only
  rw [S.emitted]
  change puncturedRows ((((fieldWidth (kernelTarget n),residueBoolWord S.modulus),partialDegree n),
    (fieldSetup (kernelTarget n)).2.2),partialSize n) = _
  rw [fieldSetup_alphabet_exact]
  exact puncturedRows_exact S.modulus _ _ _

end Emitted

end
end HaltingLCS.NativeKernelBranchRows

#print axioms HaltingLCS.NativeKernelBranchRows.partialReadout_polytime
#print axioms HaltingLCS.NativeKernelBranchRows.partialReadout_exact
#print axioms HaltingLCS.NativeKernelBranchRows.puncturedRowList_indexed
#print axioms HaltingLCS.NativeKernelBranchRows.linkRowList_indexed
