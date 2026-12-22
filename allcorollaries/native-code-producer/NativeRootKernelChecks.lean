import NativeInnerChecks
import NativeRootMassWeights

/-! The root code is the image of all binary functionals evaluated
on the actual ordered labels. Apply the established image/orthogonal
compiler to an empty constraint system, then use its parity checks
as the input of the first native kernel tester. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HaltingLCS.NativeRootKernelChecks

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeBinaryNullspace HaltingLCS.NativeBinarySelection
open HaltingLCS.NativeCoefficientRows (Row)
open HaltingLCS.NativeRootMassArithmetic (LabelRecord encLabelRecord)
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac)

abbrev Input := ℕ × List LabelRecord
def encInput : Input ↪ List Bool := encPair encUnary (encList encLabelRecord)
abbrev Output := (ℕ × List Row) × List Fraction
def encOutput : Output ↪ List Bool :=
  encPair (encPair encUnary eRows) (encList encFrac)

def labels (x : Input) : List Row := x.2.map Prod.fst

theorem labels_polytime : ComputableInPolyTime labels encInput eRows :=
  (ComputableInPolyTime.map (fst encBits encFrac)).comp (snd encUnary (encList encLabelRecord))

def checkInput (x : Input) : NativeLegalLinearImage.Input :=
  (x.1,[],labels x)

theorem checkInput_polytime :
    ComputableInPolyTime checkInput encInput NativeLegalLinearImage.encInput :=
  (fst encUnary (encList encLabelRecord)).prod ((const []).prod labels_polytime)

def checks (x : Input) : List Row :=
  basisProgram ((labels x).length,NativeLegalLinearImage.imageBasis (checkInput x))

attribute [local irreducible] labels checkInput
theorem checks_polytime : ComputableInPolyTime checks encInput eRows := by
  have hn := (length_list encBits).comp labels_polytime
  have hb := NativeLegalLinearImage.imageBasis_polytime.comp checkInput_polytime
  unfold checks
  exact basisProgram_polytime.comp (hn.prod hb)

def compileInput (x : Input) : Output :=
  (((labels x).length,checks x),x.2.map Prod.snd)

theorem compileInput_polytime : ComputableInPolyTime compileInput encInput encOutput := by
  have hm := (ComputableInPolyTime.map (snd encBits encFrac)).comp (snd encUnary (encList encLabelRecord))
  exact (((length_list encBits).comp labels_polytime).prod checks_polytime).prod hm

theorem checks_count (x : Input) : (checks x).length ≤ (labels x).length :=
  NativeInnerChecks.innerChecks_rows _ _

theorem checks_width (x : Input) (r : Row) (h : r ∈ checks x) :
    r.length = (labels x).length :=
  (scan_bounded _ (projectedRows ((labels x).length,NativeLegalLinearImage.imageBasis (checkInput x)))).2.2.2 r h

attribute [local semireducible] labels checkInput
noncomputable section

theorem equations_empty (n : ℕ) : equations n [] = ⊤ := by
  ext y
  simp [mem_equations]

theorem checks_exact (x : Input) (hw : ∀ r ∈ labels x, r.length = x.1) :
    equations (labels x).length (checks x) =
      LinearMap.range (NativeLegalLinearImage.readout x.1 (labels x)) := by
  have he := NativeInnerChecks.image_innerChecks_exact (checkInput x) (by simp [checkInput]) hw
  change equations (labels x).length (checks x) =
    (equations x.1 []).map (NativeLegalLinearImage.readout x.1 (labels x)) at he
  rw [he, equations_empty, Submodule.map_top]

end
end HaltingLCS.NativeRootKernelChecks

#print axioms HaltingLCS.NativeRootKernelChecks.compileInput_polytime
#print axioms HaltingLCS.NativeRootKernelChecks.checks_exact
