import NativeRootKernelChecks
import NativeKernelPartialMatrix
import NativeKernelHonestTable

/-! Evaluate the label vectors on the ambient dual coordinate basis.
These codewords can be dependent (evaluation can have a kernel), but
their indexing is the full ambient coordinate system in which the
paper places its basis and partial-sum relators. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace HaltingLCS.NativeRootAmbientBasis

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeKernelPartialMatrix (transpose transpose_polytime rowAt)
open HaltingLCS.NativeRootKernelChecks
open HaltingLCS.NativeKernelHonestTable (Raw encRaw)
open HaltingLCS.NativeBinarySelection (eRows rowVec)
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (encLabelRecord)

def rows (x : Input) : List Row := transpose (x.1,labels x)

theorem rows_polytime : ComputableInPolyTime rows encInput eRows :=
  transpose_polytime.comp ((fst encUnary (encList encLabelRecord)).prod labels_polytime)

theorem rows_length (x : Input) : (rows x).length = x.1 := by simp [rows,transpose]

theorem row_width (x : Input) (j : ℕ) : (rowAt (labels x,j)).length = (labels x).length := by
  simp [rowAt]

def basisInputs (x : Input) : List Raw :=
  (rows x).map (fun b => ((compileInput x).1.1,(compileInput x).1.2,b))

theorem basisInputs_polytime : ComputableInPolyTime basisInputs encInput (encList encRaw) := by
  let h := compileInput_polytime.comp (fst encInput encBits)
  let b := snd encInput encBits
  have hB : ComputableInPolyTime (fun x : Input × Row =>
      ((compileInput x.1).1.1,(compileInput x.1).1.2,x.2))
      (encPair encInput encBits) encRaw := h.fst'.fst'.prod (h.fst'.snd'.prod b)
  exact mapWithInput rows_polytime hB

theorem basisInputs_length (x : Input) : (basisInputs x).length = x.1 := by
  simp [basisInputs,rows_length]

theorem basisInputs_raw (x : Input) (i : Fin x.1) :
    (basisInputs x).get ⟨i.val,by simpa only [basisInputs_length] using i.isLt⟩ =
      ((labels x).length,checks x,rowAt (labels x,i.val)) := by
  simp [basisInputs,rows,transpose,compileInput,List.get_eq_getElem]

theorem rowAt_exact (x : Input) (i : Fin x.1) :
    rowVec (labels x).length (rowAt (labels x,i.val)) =
      NativeLegalLinearImage.readout x.1 (labels x) (Pi.single i 1) := by
  funext j
  rw [HaltingLCS.NativeBinarySelection.rowVec_getElem (row_width x i.val) j]
  change HaltingLCS.NativeBinarySelection.bitValue
    (((labels x).map (fun b => b.getD i.val false))[j.val]'(by simp)) =
    rowVec x.1 ((labels x).get j) ⬝ᵥ Pi.single i 1
  rw [List.getElem_map, dotProduct_single_one]
  rfl

end HaltingLCS.NativeRootAmbientBasis

#print axioms HaltingLCS.NativeRootAmbientBasis.basisInputs_polytime
#print axioms HaltingLCS.NativeRootAmbientBasis.basisInputs_raw
#print axioms HaltingLCS.NativeRootAmbientBasis.rowAt_exact
