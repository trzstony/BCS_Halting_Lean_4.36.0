import NativeKernelLineTable
import NativeKernelLineImage

/-! Native rows of the genuine kernel link view. The proof half uses
nonzero parameters in the same order as the actual punctured slots;
the input half repeats the zero-parameter bit exactly once per proof
occurrence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

namespace HaltingLCS.NativeKernelLinkTable

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeKernelLineReadout HaltingLCS.NativeKernelLinePower
open HaltingLCS.NativeKernelLineTable HaltingLCS.NativeConcreteKernel
open HaltingLCS.NativeConcreteKernelSetup HaltingLCS.NativeFieldMasks
open ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativeCodec
open CVY Tuple HaltingLCSKernelSampler HaltingLCSKernelCurveCorrection

def proofRows (p : TableInput) : List (List Bool) :=
  (p.2.drop 1).flatMap (fun t => p.2.map (fun b => readout (((p.1.1,t),p.1.2),b)))

def inputRow (p : TableInput) : List Bool :=
  readout (((p.1.1,List.replicate p.1.1.1 false),p.1.2),nativeBinaryOne p.1.1.1)

def linkRows (p : TableInput) : List (List Bool) :=
  proofRows p ++ (proofRows p).map (fun _ => inputRow p)

theorem proofRows_polytime : ComputableInPolyTime proofRows tableEncoding (encList encBits) := by
  let e := encPair tableEncoding encBits
  let left := fst tableEncoding encBits
  let elt := snd tableEncoding encBits
  let it := fst e encBits
  let b := snd e encBits
  have hrow : ComputableInPolyTime (fun p : (TableInput × List Bool) × List Bool =>
      readout ((((p.1.1.1.1,p.1.2),p.1.1.1.2),p.2)))
      (encPair e encBits) encBits :=
    readout_polytime.comp (((((left.fst'.fst').comp it).prod (elt.comp it)).prod
      ((left.fst'.snd').comp it)).prod b)
  have hlist : ComputableInPolyTime (fun p : TableInput × List Bool =>
      p.1.2.map (fun b => readout (((p.1.1.1,p.2),p.1.1.2),b))) e (encList encBits) :=
    mapWithInput left.snd' hrow
  have ha := snd (encPair fieldPEncoding encUnary) (encList encBits)
  exact flatMapWithInput (listDropWithInput ha (const 1)) hlist

theorem inputRow_polytime : ComputableInPolyTime inputRow tableEncoding encBits := by
  have h := fst (encPair fieldPEncoding encUnary) (encList encBits)
  have hk := h.fst'.fst'
  exact readout_polytime.comp (((h.fst'.prod ((bitsReplicate false).comp hk)).prod h.snd').prod
    (nativeBinaryOne_polytime.comp hk))

theorem linkRows_polytime : ComputableInPolyTime linkRows tableEncoding (encList encBits) :=
  listAppend' proofRows_polytime
    (mapWithInput proofRows_polytime (inputRow_polytime.comp (fst tableEncoding encBits)))

def kernelLinkMatrix (n : ℕ) : List (List Bool) :=
  linkRows (fromSetup (n,kernelDegree n))

theorem kernelLinkMatrix_polytime : ComputableInPolyTime kernelLinkMatrix encUnary (encList encBits) :=
  linkRows_polytime.comp (fromSetup_polytime.comp (id'.prod kernelDegree_polytime))

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def actualProofRows (hk : 0 < k) (d : ℕ) : List (List Bool) :=
  ((fieldOrderList M).drop 1).flatMap (fun t => (fieldOrderList M).map (columnRow M hk d t))

theorem proofRows_exact (hk : 0 < k) (d : ℕ) :
    proofRows (((k,residueBoolWord M),d), Cslib.BitString.enumList k) = actualProofRows M hk d := by
  rw [← fieldOrderList_wire M]
  simp only [proofRows, actualProofRows, ← List.map_drop, List.map_map, Function.comp_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  apply List.map_congr_left
  intro b _
  exact readout_wire_exact M hk d t b

theorem inputRow_exact (hk : 0 < k) (d : ℕ) (A : List (List Bool)) :
    inputRow (((k,residueBoolWord M),d),A) = columnRow M hk d 0 1 := by
  unfold inputRow columnRow
  simp only [nativeBinaryZero_eq_residueBoolWord, nativeBinaryOne_eq_residueBoolWord]
  rw [readout_exact M hk, residueZero_decode, residueOne_decode M hk]

theorem linkRows_exact (hk : 0 < k) (d : ℕ) :
    linkRows (((k,residueBoolWord M),d), Cslib.BitString.enumList k) =
      actualProofRows M hk d ++ List.replicate (actualProofRows M hk d).length (columnRow M hk d 0 1) := by
  rw [linkRows, proofRows_exact M hk, inputRow_exact M hk, List.map_const']

section Emitted
variable {n : ℕ} (S : Selected n)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = fieldWidth (kernelTarget n)) := ⟨S.degree⟩

theorem emitted_link_exact :
    let P := actualProofRows S.modulus (fieldWidth_pos (kernelTarget n)) (kernelDegree n)
    kernelLinkMatrix n = P ++ List.replicate P.length
      (columnRow S.modulus (fieldWidth_pos (kernelTarget n)) (kernelDegree n) 0 1) := by
  change linkRows ((((kernelFieldSetup n).1,(kernelFieldSetup n).2.1.getD []),kernelDegree n),
    (kernelFieldSetup n).2.2) = _
  rw [S.emitted]
  change linkRows (((fieldWidth (kernelTarget n),residueBoolWord S.modulus),kernelDegree n),
    (fieldSetup (kernelTarget n)).2.2) = _
  rw [fieldSetup_alphabet_exact]
  exact linkRows_exact S.modulus (fieldWidth_pos (kernelTarget n)) (kernelDegree n)

end Emitted

end

end HaltingLCS.NativeKernelLinkTable

#print axioms HaltingLCS.NativeKernelLinkTable.kernelLinkMatrix_polytime
#print axioms HaltingLCS.NativeKernelLinkTable.emitted_link_exact
