import NativeCVYExposureGeometry
import NativeFieldMasks

/-! The emitted CVY field and ordered numeric ambient point names agree
with the actual finite geometry, not merely as unordered supports. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeCVYGeometryExact

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple Polynomial CanonicalVerifierLines
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open HaltingLCS.NativeFieldMasks (searchModulus_complete_any)
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeChunks

noncomputable section

structure Selected (n : ℕ) where
  modulus : Vector Bit (manuscriptFieldBits n + 1)
  emitted : manuscriptFieldWord n = some (residueBoolWord modulus)
  monic : (Modulus modulus).Monic
  irreducible : Irreducible (Modulus modulus)
  degree : (Modulus modulus).natDegree = manuscriptFieldBits n
  leading : modulus.get (Fin.last (manuscriptFieldBits n)) = 1

theorem exists_emitted (n : ℕ) : Nonempty (Selected n) := by
  have hT : 1 < manuscriptTarget n :=
    (show 1 < bitGridSide n by have := bitGridSide_ge_four n; omega).trans_le (le_max_left ..)
  have hk : 0 < manuscriptFieldBits n := Nat.clog_pos (by decide) hT
  obtain ⟨M,hfind⟩ := searchModulus_complete_any hk
  obtain ⟨hm,hi,hd⟩ := searchBinaryModulus_sound hk hfind
  have hLead : M.get (Fin.last (manuscriptFieldBits n)) = 1 := by
    have hh := List.mem_of_find?_eq_some hfind
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hh
    exact Vector.getElem_push_eq
  refine ⟨⟨M,?_ ,hm,hi,hd,hLead⟩⟩
  unfold manuscriptFieldWord
  rw [nativeSearchModulus_counted (manuscriptScalarBudget_admits (n,false)), chargedSearchModulus_exact]
  change (searchBinaryModulus (manuscriptFieldBits n)).map residueBoolWord = _
  rw [hfind]
  rfl

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

theorem wire_length (x : K M) : (wire M x).length = k := by simp [wire,residueBoolWord]

theorem wire_value (x : K M) : ofBits (wire M x) = (label M x).val :=
  fieldLabel_exact M (Fact.out) (Fact.out) x

def pointDecode (d : ℕ) : Fin (2^(k*d)) ≃ Point (K M) d :=
  (finCongr (pow_mul 2 k d)).trans (pointLabel (label M)).symm

theorem pointDecode_value (i : Fin (2^(k*d))) :
    (pointLabel (label M) (pointDecode M d i)).val = i.val := by
  change (pointLabel (label M) ((pointLabel (label M)).symm (Fin.cast (pow_mul 2 k d) i))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem packedPoint_exact (i : Fin (2^(k*d))) :
    (List.ofFn (wire M ∘ pointDecode M d i)).flatten = Cslib.BitString.lowBits (k*d) i.val := by
  let a := pointDecode M d i
  have hlen : (List.ofFn (wire M ∘ pointDecode M d i)).flatten.length =
      (Cslib.BitString.lowBits (k * d) i.val).length := by
    change (List.ofFn (fun j => wire M (a j))).flatten.length = _
    rw [flatten_len _ (fun j => wire_length M (a j))]
    simp [Cslib.BitString.lowBits]
  apply Cslib.BitString.lsbValue_injective hlen
  rw [Cslib.BitString.lsbValue_lowBits i.isLt, Cslib.BitString.lsbValue_eq_foldr_bit]
  change nativePointCode (List.ofFn (fun j => wire M (a j))) = i.val
  rw [nativePointCode_exact (label M) (wire M) (wire_length M) (wire_value M)]
  exact pointDecode_value M i

theorem ambient_order_exact (budget : ℕ) (hb : 2^(k*d) ≤ nativeLayoutFieldBudget budget) :
    ambient ((budget,k,d),residueBoolWord M) =
      List.ofFn (fun i : Fin (2^(k*d)) => List.ofFn (wire M ∘ pointDecode M d i)) := by
  unfold ambient nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact hb, Cslib.BitString.enumList_eq_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change chunks ((k,d),List.ofFn ((Cslib.BitString.equivFin (k*d)).symm i)) = _
  rw [← Cslib.BitString.lowBits_eq_ofFn_equivFin_symm, ← packedPoint_exact M i]
  exact chunks_flatten_ofFn _ (fun j => wire_length M (pointDecode M d i j))

theorem scalar_order_exact (budget : ℕ) (hb : 2^k ≤ nativeLayoutFieldBudget budget) :
    scalars ((budget,k,d),residueBoolWord M) = List.ofFn (wire M ∘ (label M).symm) := by
  unfold scalars nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact hb, Cslib.BitString.enumList_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [← Cslib.BitString.lowBits_eq_ofFn_equivFin_symm]
  exact (firstLabels_wire M (nativeField_card M).ge i).symm

end

end HaltingLCS.NativeCVYGeometryExact

#print axioms HaltingLCS.NativeCVYGeometryExact.exists_emitted
#print axioms HaltingLCS.NativeCVYGeometryExact.ambient_order_exact
#print axioms HaltingLCS.NativeCVYGeometryExact.scalar_order_exact
