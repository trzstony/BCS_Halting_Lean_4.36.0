import NativeKernelHonestProof
import NativeKernelBitNames
import Mathlib.Data.List.GetD

/-! Emit a whole honest table from the raw dimension, checks and input
bits in the same radix order as the native verifier's global names.
The suffix has one entry for each actual point/mask pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestTable

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple CVY HaltingLCSKernelSampler HaltingLCSCodeView
open ProjectionPCPFieldBitNativePointCode ProjectionPCPFieldBitNativeChunks
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeBinarySelection (rowVec bitValue bitValue_true bitValue_false)
open NativeKernelPaddedInterpolation (FieldParams encFieldParams)
open NativeKernelBitNames

abbrev Raw := ℕ × (List Row × Row)
def encRaw : Raw ↪ List Bool := encPair encUnary (encPair (encList encBits) encBits)

def inputPrefix (p : Raw) : Row := (List.range p.1).map (fun i => p.2.2.getD i false)

theorem inputPrefix_polytime : ComputableInPolyTime inputPrefix encRaw encBits := by
  let a := fst encUnary (encPair (encList encBits) encBits)
  let b := snd encUnary (encPair (encList encBits) encBits)
  exact mapToBitsWithInput (range.comp a)
    (bitsGetDWithInput (b.snd'.comp (fst encRaw encUnary)) (snd encRaw encUnary) false)

theorem inputPrefix_length (p : Raw) : (inputPrefix p).length = p.1 := by
  simp [inputPrefix]

theorem inputPrefix_getD (p : Raw) (j : ℕ) (hj : j < p.1) :
    (inputPrefix p).getD j false = p.2.2.getD j false := by
  rw [List.getD_eq_getElem _ _ (by simpa only [inputPrefix_length] using hj)]
  simp only [inputPrefix,List.getElem_map,List.getElem_range]

def pointSize (m : ℕ) : ℕ := (m + m) + 1

def suffixArity (n : ℕ) : ℕ := pointSize (kernelM n) + 1

def suffixArgs (n : ℕ) : ℕ × ℕ :=
  (NativeKernelResources.budget n,fieldWidth (kernelTarget n) * suffixArity n)

def suffixWords (n : ℕ) : List (List Bool) := nativeBoundedEnumeration (suffixArgs n)

def suffixCount (n : ℕ) : ℕ := (suffixWords n).length

section SuffixRuntime

attribute [local irreducible] kernelM kernelTarget fieldWidth NativeKernelResources.budget nativeBoundedEnumeration

private theorem suffixArity_polytime : ComputableInPolyTime suffixArity encUnary encUnary := by
  unfold suffixArity pointSize
  exact unary_add' (unary_add' (unary_add' kernelM_polytime kernelM_polytime) (const 1)) (const 1)

private theorem suffixArgs_polytime : ComputableInPolyTime suffixArgs encUnary nativeEnumerationEncoding :=
  NativeKernelResources.budget_polytime.prod
    (unary_mul' (fieldWidth_polytime.comp kernelTarget_polytime) suffixArity_polytime)

private theorem suffixWords_polytime :
    ComputableInPolyTime suffixWords encUnary (encList encBits) :=
  nativeBoundedEnumeration_polytime.comp suffixArgs_polytime

theorem suffixCount_polytime : ComputableInPolyTime suffixCount encUnary encUnary :=
  (length_list encBits).comp suffixWords_polytime

end SuffixRuntime

theorem suffixCount_exact (n : ℕ) :
    suffixCount n = (2 ^ fieldWidth (kernelTarget n)) ^ (pointSize (kernelM n)) *
      2 ^ fieldWidth (kernelTarget n) := by
  have h := NativeKernelResources.admits n (pointSize (kernelM n)+1) (by simp [pointSize])
  have hb := h.trans (show NativeKernelResources.budget n ≤
      nativeLayoutFieldBudget (NativeKernelResources.budget n) by
    unfold nativeLayoutFieldBudget
    omega)
  unfold suffixCount suffixWords suffixArgs suffixArity nativeBoundedEnumeration
  rw [nativeBoundedWidth_exact hb,Cslib.BitString.length_enumList,Nat.pow_mul,Nat.pow_succ]

abbrev Prepared := FieldParams × (ℕ × (ℕ × (ℕ × (List Row × Row))))
def encPrepared : Prepared ↪ List Bool :=
  encPair encFieldParams
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encBits) encBits))))

def prepare (p : Raw) : Prepared :=
  ((fieldWidth (kernelTarget p.1),(kernelFieldSetup p.1).2.1.getD []),
    p.1,kernelH p.1,kernelM p.1,p.2.1,p.2.2)

theorem prepare_polytime : ComputableInPolyTime prepare encRaw encPrepared := by
  let n := fst encUnary (encPair (encList encBits) encBits)
  let b := snd encUnary (encPair (encList encBits) encBits)
  have hM := ((kernelFieldSetup_polytime.comp n).snd'.fst').optionGetDWithInput (const [])
  have hP := ((fieldWidth_polytime.comp kernelTarget_polytime).comp n).prod hM
  exact hP.prod (n.prod ((kernelH_polytime.comp n).prod ((kernelM_polytime.comp n).prod b)))

abbrev TermInput := Prepared × ℕ
def encTerm : TermInput ↪ List Bool := encPair encPrepared encUnary

def proofRequest (p : TermInput) : NativeKernelHonestProof.NamedInput :=
  let (f,n,h,m,mat,bits) := p.1
  (f,n,h,m,mat,bits,uncode ((f.1,pointSize m),p.2 / 2^f.1), Cslib.BitString.lowBits f.1 p.2)

theorem proofRequest_polytime :
    ComputableInPolyTime proofRequest encTerm NativeKernelHonestProof.namedEncoding := by
  let p := fst encPrepared encUnary
  let t := unary_to_binary.comp (snd encPrepared encUnary)
  have hK := p.fst'.fst'
  have hM := p.snd'.snd'.snd'.fst'
  have hd : ComputableInPolyTime (fun p : TermInput => pointSize p.1.2.2.2.1) encTerm encUnary :=
    unary_add' (unary_add' hM hM) (const 1)
  let q := p.snd'.snd'.snd'.snd'
  have hpt := uncode_polytime.comp ((hK.prod hd).prod (binary_div' t (binary_two_pow.comp hK)))
  have hmask := bitsLow hK t
  exact p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod
    (hM.prod (q.fst'.prod (q.snd'.prod (hpt.prod hmask))))))

def proofTerm : TermInput → Bool := NativeKernelHonestProof.namedProofBit ∘ proofRequest

theorem proofTerm_polytime : ComputableInPolyTime proofTerm encTerm encBool :=
  NativeKernelHonestProof.namedProofBit_polytime.comp proofRequest_polytime

def proofIndices (p : Prepared) : List ℕ := List.range (suffixCount p.2.1)

section SuffixMap
attribute [local irreducible] suffixCount proofTerm

private theorem preparedSize_polytime :
    ComputableInPolyTime (fun p : Prepared => p.2.1) encPrepared encUnary := by
  let p : ComputableInPolyTime (id : Prepared → Prepared) encPrepared encPrepared := id'
  exact p.snd'.fst'

theorem proofIndices_polytime :
    ComputableInPolyTime proofIndices encPrepared (encList encUnary) :=
  unary_range' (suffixCount_polytime.comp preparedSize_polytime)

def preparedSuffix (p : Prepared) : Row := (proofIndices p).map (fun i => proofTerm (p,i))

theorem preparedSuffix_polytime : ComputableInPolyTime preparedSuffix encPrepared encBits :=
  mapToBitsWithInput (list := proofIndices) (f := fun p i => proofTerm (p,i))
    proofIndices_polytime proofTerm_polytime

end SuffixMap

def proofSuffix : Raw → Row := preparedSuffix ∘ prepare

theorem proofSuffix_polytime : ComputableInPolyTime proofSuffix encRaw encBits :=
  preparedSuffix_polytime.comp prepare_polytime

theorem proofSuffix_length (p : Raw) : (proofSuffix p).length = suffixCount p.1 := by
  simp [proofSuffix,preparedSuffix,proofIndices,prepare]

def honestTable (p : Raw) : Row := inputPrefix p ++ proofSuffix p

theorem honestTable_eq (p : Raw) : honestTable p = inputPrefix p ++ proofSuffix p := rfl

theorem honestTable_polytime : ComputableInPolyTime honestTable encRaw encBits :=
  bitsAppend inputPrefix_polytime proofSuffix_polytime

theorem honestTable_length (p : Raw) : (honestTable p).length = p.1 + suffixCount p.1 := by
  simp [honestTable,inputPrefix_length,proofSuffix_length]

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq
variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "m₀" => Chosen.gridDimension n
local notation "d₀" => ((m₀ + m₀) + 1)
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat
local notation "raw" => ((n,mat,bits) : Raw)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

local notation "κ" => label S.modulus
local notation "nm" => NativeConcreteViewLabels.nameEquiv S.modulus n d₀

theorem prepare_exact :
    prepare raw = ((k₀, residueBoolWord S.modulus),n,Chosen.gridSide n,m₀,mat,bits) := by
  simp only [prepare,S.emitted,Option.getD_some]
  rfl

private theorem mask_bits (b : Q) :
    Cslib.BitString.lowBits k₀ (κ b).val = wire S.modulus b := by
  have hh : (wire S.modulus b).length = k₀ := by simp [wire,residueBoolWord]
  have he : Cslib.BitString.lsbValue (wire S.modulus b) = (κ b).val := by
    rw [Cslib.BitString.lsbValue_eq_foldr_bit]
    change ofBits (residueBoolWord (residueEncode S.modulus S.monic S.degree b)) = _
    exact fieldLabel_exact S.modulus S.monic S.degree b
  rw [← he]
  exact (congrArg (fun k => Cslib.BitString.lowBits k (Cslib.BitString.lsbValue (wire S.modulus b)))
    hh.symm).trans (Cslib.BitString.lowBits_lsbValue _)

def proofIndex (z : Pt Q d₀) (b : Q) : ℕ := (κ b).val + 2^k₀ * nativePointCode (pointWord S.modulus z)

theorem proofIndex_bound (z : Pt Q d₀) (b : Q) : proofIndex S z b < suffixCount n := by
  have hcode := (CanonicalVerifierLines.pointLabel κ z).isLt
  rw [← point_code] at hcode
  have hb := (κ b).isLt
  rw [suffixCount_exact]
  change (κ b).val + _ * _ < (2^k₀)^d₀ * 2^k₀
  calc
    _ < 2^k₀ * (nativePointCode (pointWord S.modulus z) + 1) := by
      rw [Nat.mul_succ]; omega
    _ ≤ _ := by
      rw [Nat.mul_comm ((2^k₀)^d₀) (2^k₀)]
      exact Nat.mul_le_mul_left _ hcode

theorem proofIndex_name (z : Pt Q d₀) (b : Q) :
    (nm (.inr (z,b))).val = n + proofIndex S z b := by
  rw [NativeConcreteViewLabels.proof_name,proofIndex,point_code]

theorem proofRequest_exact (z : Pt Q d₀) (b : Q) :
    proofRequest (prepare raw,proofIndex S z b) = NativeKernelHonestProof.forName S mat bits z b := by
  let u := nativePointCode (pointWord S.modulus z)
  have hQ : 0 < 2^k₀ := by positivity
  have hb := (κ b).isLt
  have hdiv : ((κ b).val + 2^k₀ * u) / 2^k₀ = u := by
    rw [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hb,Nat.zero_add]
  have hmod : Cslib.BitString.lowBits k₀ ((κ b).val + 2^k₀ * u) = wire S.modulus b := by
    rw [← Cslib.BitString.lowBits_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,mask_bits]
  rw [prepare_exact S mat bits]
  change ((k₀,residueBoolWord S.modulus),n,Chosen.gridSide n,m₀,mat,bits,
    uncode ((k₀,d₀),((κ b).val + 2^k₀ * u) / 2^k₀),
    Cslib.BitString.lowBits k₀ ((κ b).val + 2^k₀ * u)) = _
  rw [hdiv,hmod,uncode_exact]
  rfl

theorem proofSuffix_getD (p : Raw) (i : ℕ) (hi : i < suffixCount p.1) :
    (proofSuffix p).getD i false = proofTerm (prepare p,i) := by
  rw [List.getD_eq_getElem _ _ (by rwa [proofSuffix_length])]
  simp only [proofSuffix,Function.comp_apply,preparedSuffix,proofIndices,List.getElem_map,List.getElem_range]

set_option maxHeartbeats 850000 in
/-- Exact evaluation of this stored proof bit at its suffix index. -/
theorem proofSuffix_exact (hn : 0 < n) (z : Pt Q d₀) (b : Q) :
    (proofSuffix raw).getD (proofIndex S z b) false =
      binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) z b) := by
  rw [proofSuffix_getD raw _ (proofIndex_bound S z b), proofTerm, Function.comp_apply,
    proofRequest_exact S mat bits z b]
  exact NativeKernelHonestProof.namedProofBit_exact S mat bits hn z b

private theorem bitValue_read (b : ZMod 2) : bitValue (binaryRead b) = b := by
  fin_cases b <;> decide

theorem honestTable_input (a : Fin n) :
    (honestTable raw).getD a.val false = bits.getD a.val false := by
  rw [honestTable,List.getD_append _ _ _ _ (by rw [inputPrefix_length]; exact a.isLt)]
  exact inputPrefix_getD raw a.val a.isLt

theorem honestTable_proof (hn : 0 < n) (z : Pt Q d₀) (b : Q) :
    (honestTable raw).getD (nm (.inr (z,b))).val false =
      binaryRead (typedProof ((D₀).honestTable (rowVec n bits)) z b) := by
  rw [proofIndex_name, honestTable,List.getD_append_right _ _ _ _ (by simp [inputPrefix_length]),
    inputPrefix_length,Nat.add_sub_cancel_left]
  exact proofSuffix_exact S mat bits hn z b

/-- Binary table equals the pinned honest linear map after the verifier's
exact native global name permutation. -/
theorem honestTable_exact (hn : 0 < n) (a : Name Q Q n d₀) :
    bitValue ((honestTable raw).getD (nm a).val false) =
      (D₀).honestTable (rowVec n bits) ((Fintype.equivFin _) a) := by
  cases a with
  | inl i =>
    rw [NativeConcreteViewLabels.input_name,honestTable_input]
    change rowVec n bits i = typedInput ((D₀).honestTable (rowVec n bits)) i
    exact (HaltingLCSKernelSampler.honestTable_input (D₀) (rowVec n bits) i).symm
  | inr a =>
    obtain ⟨z,b⟩ := a
    rw [honestTable_proof S mat bits hn,bitValue_read]
    rfl

end
end HaltingLCS.NativeKernelHonestTable

#print axioms HaltingLCS.NativeKernelHonestTable.honestTable_polytime
#print axioms HaltingLCS.NativeKernelHonestTable.honestTable_exact
#print axioms HaltingLCS.NativeKernelHonestTable.proofSuffix_exact
