import NativeKernelCurveInputs
import NativePartialNodesExact
import NativeConcreteViewLaw

/-! Arithmetic punctured curve inputs are precisely the concrete
verifier's nodes and locations, including repeated substitution points. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
namespace HaltingLCS.NativeKernelCurveInputsExact

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple HaltingLCSKernelSampler
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeConcreteViewLaw (zero_label)
open HaltingLCS.NativeKernelBitNames HaltingLCS.NativeKernelCurveInputs
open HaltingLCS.NativeFieldMasks
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeCodec

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List (List Bool))
local notation "k" => fieldWidth (kernelTarget n)
local notation "h" => Chosen.gridSide n
local notation "m" => Chosen.gridDimension n
local notation "M" => S.modulus
local notation "F" => K M
local notation "D" => actual S mat

local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = k) := ⟨S.degree⟩

theorem fieldWords_exact :
    fieldWords n = (HaltingLCS.NativeKernelLineTable.fieldOrderList M).map (wire M) := by
  rw [HaltingLCS.NativeKernelLineTable.fieldOrderList_wire,fieldWords,kernelFieldSetup,
    fieldSetup_alphabet_exact]

theorem modulus_exact : modulus n = residueBoolWord M := by
  simp only [modulus,S.emitted,Option.getD_some]

theorem fieldWords_get {j : ℕ} (hj : j < 2^k) :
    (fieldWords n).getD j [] = Cslib.BitString.lowBits k j := by
  rw [fieldWords,kernelFieldSetup,fieldSetup_alphabet_exact,Cslib.BitString.enumList_eq_ofFn,
    List.getD_eq_getElem _ _ (by simpa),List.getElem_ofFn]
  exact (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm k ⟨j,hj⟩).symm

theorem zero_exact : zero n = wire M 0 := by
  have hk : 0 < 2^k := Nat.two_pow_pos _
  have h₀ : label M 0 = ⟨0,hk⟩ := Fin.ext (zero_label M)
  have hs : 1 ≤ Fintype.card F := Fintype.card_pos
  have hf : firstLabels M hs (0 : Fin 1) = 0 := by
    apply (label M).injective
    change (label M) ((label M).symm ⟨0,hk⟩) = label M 0
    rw [Equiv.apply_symm_apply, h₀]
  rw [zero,fieldWords_get hk,← hf]
  exact (firstLabels_wire M hs (0 : Fin 1)).symm

theorem grid_wire (a : Fin h) : Cslib.BitString.lowBits k a.val = wire M ((D).grid a) := by
  have hs : h ≤ Fintype.card F := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective ((D).grid : Fin h → F) (D).grid.injective
  exact (firstLabels_wire M hs a).symm

theorem gamma_wire (j : Fin (1 + (m+1))) :
    Cslib.BitString.lowBits k j.val = wire M ((D).gamma ((actualTagIndex m).symm j)) := by
  have hs : 1+(m+1) ≤ Fintype.card F := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      ((D).gamma ∘ (actualTagIndex m).symm) ((D).gamma.injective.comp (actualTagIndex m).symm.injective)
  have he : (D).gamma ((actualTagIndex m).symm j) = firstLabels M hs j := by
    change firstLabels M hs (actualTagIndex m ((actualTagIndex m).symm j)) = _
    rw [Equiv.apply_symm_apply]
  rw [he]
  exact (firstLabels_wire M hs j).symm

theorem gammaX_wire : zero n = wire M ((D).gamma (.inl ())) := by
  have hp : 0 < 1 + (m+1) := by omega
  let j : Fin (1+(m+1)) := ⟨0,hp⟩
  have hval : (actualTagIndex m (Sum.inl ())).val = j.val := rfl
  have he : actualTagIndex m (Sum.inl ()) = j := Fin.ext hval
  have htag : (actualTagIndex m).symm j = Sum.inl () := by
    rw [← he, Equiv.symm_apply_apply]
  have hgamma := gamma_wire S mat j
  rw [htag] at hgamma
  rw [zero,fieldWords_get (Nat.two_pow_pos k)]
  exact hgamma

theorem slice_words (a b : ℕ) (hab : a+b ≤ 2^k) :
    ((fieldWords n).drop a).take b =
      List.ofFn (fun i : Fin b => Cslib.BitString.lowBits k (a+i.val)) := by
  have he : fieldWords n = Cslib.BitString.enumList k := by
    rw [fieldWords,kernelFieldSetup,fieldSetup_alphabet_exact]
  rw [he,Cslib.BitString.enumList_eq_ofFn]
  apply List.ext_getElem (by simp [min_eq_left (by omega : b ≤ 2^k-a)])
  intro j hj hj'
  have hjb : j < b := by simpa using hj'
  simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
  exact (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm k ⟨a+j,by omega⟩).symm

theorem grid_words :
    (fieldWords n).take h = List.ofFn (fun a : Fin h => wire M ((D).grid a)) := by
  have hh : h ≤ 2^k := by
    rw [← nativeField_card M]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      ((D).grid : Fin h → F) (D).grid.injective
  rw [show (fieldWords n).take h = ((fieldWords n).drop 0).take h from rfl,
    slice_words 0 h (by omega)]
  exact congrArg List.ofFn (funext (fun i => by simpa only [Nat.zero_add] using grid_wire S mat i))

theorem gamma_words :
    ((fieldWords n).drop 1).take (m+1) =
      List.ofFn (fun a : Fin (m+1) => wire M ((D).gamma (.inr a))) := by
  have hg : 1+(m+1) ≤ 2^k := by
    rw [← nativeField_card M]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      ((D).gamma ∘ (actualTagIndex m).symm) ((D).gamma.injective.comp (actualTagIndex m).symm.injective)
  rw [slice_words 1 (m+1) hg]
  apply congrArg List.ofFn
  funext i
  have hi : (actualTagIndex m (.inr i)).val = 1+i.val := rfl
  rw [← hi]
  exact (gamma_wire S mat (actualTagIndex m (.inr i))).trans
    (congrArg (wire M ∘ (D).gamma) ((actualTagIndex m).symm_apply_apply (.inr i)))

def splitCode (z : Fin (m+m) → F) : ℕ := nativePointCode (pointWord M z)

private theorem ofFn_addCases_map {A B : Type} {u v : ℕ} (f : A → B)
    (i : Fin u → A) (j : Fin v → A) :
    List.ofFn (fun t => f (Fin.addCases i j t)) = List.ofFn (f ∘ i) ++ List.ofFn (f ∘ j) := by
  rw [List.ofFn_add]
  have hleft (t : Fin u) :
      f (Fin.addCases i j (Fin.castLE (Nat.le_add_right u v) t)) = f (i t) := by
    have ht : Fin.castLE (Nat.le_add_right u v) t = t.castAdd v := Fin.ext rfl
    rw [ht,Fin.addCases_left]
  simp only [Fin.addCases_right]
  exact congrArg (fun xs : List B => xs ++ List.ofFn (f ∘ j))
    (congrArg (fun p : Fin u → B => List.ofFn p) (funext hleft))

theorem partialPoint_exact (i j : Fin m → F) :
    partialPoint (n,splitCode S (Fin.addCases i j)) = pointWord M i ++ pointWord M j := by
  change uncode ((k,m+m),nativePointCode (pointWord M (Fin.addCases i j))) = _
  rw [uncode_exact]
  exact ofFn_addCases_map (wire M) i j

theorem partialNodeInput_exact (i j : Fin m → F) :
    partialNodeInput (n,splitCode S (Fin.addCases i j)) =
      NativePartialNodes.fromPartial (wire M) (D).grid ((D).gamma (.inl ()))
        ((D).gamma ∘ Sum.inr) i j := by
  have hi : (pointWord M i).length = m := by simp [pointWord]
  unfold partialNodeInput NativePartialNodes.fromPartial
  change (zero n,zero n,((fieldWords n).drop 1).take (m+1),(fieldWords n).take h,
    (partialPoint (n,splitCode S (Fin.addCases i j))).take m,
    (partialPoint (n,splitCode S (Fin.addCases i j))).drop m) = _
  rw [partialPoint_exact S i j, gamma_words S mat, grid_words S mat, gammaX_wire S mat]
  have hz := zero_exact S
  have hx := gammaX_wire S mat
  simp only [← hi,List.take_left,List.drop_left]
  rw [← hx,hz]
  rfl

theorem linkLocation_exact (i : Fin n) :
    linkLocation (n,i.val) = pointWord M ((D).inputLocation i) := by
  change NativePartialNodes.wireTag (zero n) (List.replicate m (zero n))
    ((List.range m).map fun j => linkDigit ((n,i.val),j)) =
      NativePartialNodes.encodePoint (wire M)
        (tagged ((D).gamma (.inl ())) 0 ((D).grid ∘ (D).col i))
  calc
    _ = NativePartialNodes.wireTag (wire M ((D).gamma (.inl ())))
        (NativePartialNodes.encodePoint (wire M) (0 : Fin m → F))
        (NativePartialNodes.encodePoint (wire M) ((D).grid ∘ (D).col i)) := ?_
    _ = _ := (NativePartialNodes.tagged_exact _ _ _ _).symm
  congr 1
  · exact gammaX_wire S mat
  · simp only [NativePartialNodes.encodePoint,zero_exact S]
    exact (List.ofFn_const ..).symm
  · apply List.ext_getElem (by simp [NativePartialNodes.encodePoint])
    intro j hj hj'
    have hjm : j < m := by simpa [NativePartialNodes.encodePoint] using hj'
    simp only [List.getElem_map,List.getElem_range,NativePartialNodes.encodePoint,List.getElem_ofFn]
    let a : Fin m := ⟨j,hjm⟩
    change Cslib.BitString.lowBits k (place i a).val = wire M ((D).grid (place i a))
    exact grid_wire S mat (place i a)

end
end HaltingLCS.NativeKernelCurveInputsExact

#print axioms HaltingLCS.NativeKernelCurveInputsExact.partialNodeInput_exact
#print axioms HaltingLCS.NativeKernelCurveInputsExact.linkLocation_exact
