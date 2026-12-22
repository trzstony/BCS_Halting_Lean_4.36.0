import NativeKernelLineReadout
import NativeConcreteKernelSetup

/-! Actual ordinary-line readout matrix emitted from the native kernel
field initialization. Both row coordinates use the same residue order;
the columns use degree then binary coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeKernelLineTable

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCS.NativeKernelLineReadout HaltingLCS.NativeKernelLinePower
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks
open ProjectionPCPFieldBitNativeColumns ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeFieldLabel
open CVY Tuple HaltingLCSKernelSampler

abbrev TableInput := (FieldP × ℕ) × List (List Bool)

def tableEncoding : TableInput ↪ List Bool :=
  encPair (encPair fieldPEncoding encUnary) (encList encBits)

def rows (p : TableInput) : List (List Bool) :=
  p.2.flatMap (fun t => p.2.map (fun b => readout (((p.1.1,t),p.1.2),b)))

theorem rows_polytime : ComputableInPolyTime rows tableEncoding (encList encBits) := by
  let et := encPair tableEncoding encBits
  let left := fst tableEncoding encBits
  let elt := snd tableEncoding encBits
  let it := fst et encBits
  let b := snd et encBits
  have hrow : ComputableInPolyTime (fun p : (TableInput × List Bool) × List Bool =>
      readout ((((p.1.1.1.1,p.1.2),p.1.1.1.2),p.2)))
      (encPair et encBits) encBits :=
    readout_polytime.comp (((((left.fst'.fst').comp it).prod (elt.comp it)).prod
      ((left.fst'.snd').comp it)).prod b)
  have hlist : ComputableInPolyTime (fun p : TableInput × List Bool =>
      p.1.2.map (fun b => readout (((p.1.1.1,p.2),p.1.1.2),b))) et (encList encBits) :=
    mapWithInput left.snd' hrow
  exact flatMapWithInput (snd (encPair fieldPEncoding encUnary) (encList encBits)) hlist

def fromSetup (p : ℕ × ℕ) : TableInput :=
  let S := kernelFieldSetup p.1
  (((S.1,S.2.1.getD []),p.2),S.2.2)

def native (p : ℕ × ℕ) : List (List Bool) := rows (fromSetup p)

theorem fromSetup_polytime : ComputableInPolyTime fromSetup (encPair encUnary encUnary) tableEncoding := by
  have hh := kernelFieldSetup_polytime.comp (fst encUnary encUnary)
  have hm := hh.snd'.fst'.optionGetDWithInput (const [])
  exact (((hh.fst'.prod hm).prod (snd encUnary encUnary)).prod hh.snd'.snd')

theorem native_polytime : ComputableInPolyTime native (encPair encUnary encUnary) (encList encBits) :=
  rows_polytime.comp fromSetup_polytime

/-- The actual kernel line degree is computed from the input width. -/
def kernelMatrix (n : ℕ) : List (List Bool) := native (n,kernelDegree n)

theorem kernelMatrix_polytime : ComputableInPolyTime kernelMatrix encUnary (encList encBits) :=
  native_polytime.comp (id'.prod kernelDegree_polytime)

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]

def columnRow (hk : 0 < k) (d : ℕ) (t b : K M) : List Bool :=
  (List.ofFn fun j : Fin (d+1) => List.ofFn fun i : Fin k =>
    binaryRead (fieldEncode (lambda M hk) b (residueDecode M (basisVector i) * t^j.val))).flatten

theorem readout_wire_exact (hk : 0 < k) (d : ℕ) (t b : K M) :
    readout ((((k,residueBoolWord M),wire M t),d),wire M b) = columnRow M hk d t b := by
  unfold wire columnRow
  rw [readout_exact M hk]
  simp only [residueDecode_encode]

def fieldOrderList : List (K M) := List.ofFn (label M).symm

theorem fieldOrderList_wire :
    (fieldOrderList M).map (wire M) = Cslib.BitString.enumList k := by
  rw [fieldOrderList, List.map_ofFn, Cslib.BitString.enumList_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  exact (firstLabels_wire M (nativeField_card M).ge i).trans
    (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm k i)

theorem rows_exact (hk : 0 < k) (d : ℕ) :
    rows (((k,residueBoolWord M),d), Cslib.BitString.enumList k) =
      (fieldOrderList M).flatMap (fun t => (fieldOrderList M).map (columnRow M hk d t)) := by
  rw [← fieldOrderList_wire M]
  simp only [rows, List.map_map, Function.comp_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  apply List.map_congr_left
  intro b _
  exact readout_wire_exact M hk d t b

section Emitted
variable {n : ℕ} (S : Selected n)
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = fieldWidth (kernelTarget n)) := ⟨S.degree⟩

theorem emitted_rows_exact (d : ℕ) :
    native (n,d) = (fieldOrderList S.modulus).flatMap (fun t =>
      (fieldOrderList S.modulus).map (columnRow S.modulus (fieldWidth_pos (kernelTarget n)) d t)) := by
  change rows ((((kernelFieldSetup n).1,(kernelFieldSetup n).2.1.getD []),d),
    (kernelFieldSetup n).2.2) = _
  rw [S.emitted]
  change rows (((fieldWidth (kernelTarget n),residueBoolWord S.modulus),d),
    (fieldSetup (kernelTarget n)).2.2) = _
  rw [fieldSetup_alphabet_exact]
  exact rows_exact S.modulus (fieldWidth_pos (kernelTarget n)) d

theorem emitted_matrix_exact :
    kernelMatrix n = (fieldOrderList S.modulus).flatMap (fun t =>
      (fieldOrderList S.modulus).map
        (columnRow S.modulus (fieldWidth_pos (kernelTarget n)) (kernelDegree n) t)) :=
  emitted_rows_exact S (kernelDegree n)

end Emitted

end

end HaltingLCS.NativeKernelLineTable

#print axioms HaltingLCS.NativeKernelLineTable.native_polytime
#print axioms HaltingLCS.NativeKernelLineTable.emitted_rows_exact
#print axioms HaltingLCS.NativeKernelLineTable.kernelMatrix_polytime
#print axioms HaltingLCS.NativeKernelLineTable.emitted_matrix_exact
