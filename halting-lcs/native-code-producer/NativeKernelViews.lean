import NativeKernelDraws
import NativeKernelBranchRows
import NativeKernelCurveInputs
import NativeKernelOrdinarySlots
import NativeKernelLinkTable

/-! The actual coefficient/readout views for the three native kernel
branches, with binary rational mass carried unchanged. The arithmetic
key is the draw's list index, independent of its branch or payload. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace HaltingLCS.NativeKernelViews

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeKernelDraws (Occurrence encOccurrence encDraw)
open HaltingLCS.NativeKernelCurveInputs
open HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeBinarySelection (eRows)
open HaltingLCS.NativeRootMassArithmetic (encFrac)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativePointCode

abbrev Context := ℕ × (ℕ × List (List Bool))
def encContext : Context ↪ List Bool := encPair encUnary (encPair encUnary eRows)
abbrev Input := Context × (Occurrence × ℕ)
def encInput : Input ↪ List Bool := encPair encContext (encPair encOccurrence encUnary)

def n (x : Input) : ℕ := x.1.2.1
def noiseDraw (x : Input) : DrawData := (n x,x.2.1.1.2)
abbrev cutDegree := NativeKernelBranchRows.partialDegree
theorem cutDegree_polytime : ComputableInPolyTime cutDegree encUnary encUnary :=
  NativeKernelBranchRows.partialDegree_polytime

def partialCore (x : Input) : NativeKernelPartialMatrix.Input :=
  let v := n x
  (((width v,modulus v),v,kernelH v,kernelM v,x.1.2.2,partialPoint (v,x.2.1.1.2.1)),cutDegree v)

def lineCore (x : Input) : NativeKernelOrdinarySlots.Input :=
  let v := n x
  (((v,width v),kernelM v + kernelM v + 1),modulus v,fieldWords v,x.2.1.1.2)

abbrev puncturedReadout := NativeKernelBranchRows.partialReadout
theorem puncturedReadout_polytime :
    ComputableInPolyTime puncturedReadout encUnary eRows :=
  NativeKernelBranchRows.partialReadout_polytime

private theorem n_polytime : ComputableInPolyTime n encInput encUnary :=
  (fst encContext (encPair encOccurrence encUnary)).snd'.fst'

private theorem args_polytime :
    ComputableInPolyTime (fun x : Input => x.2.1.1.2) encInput (encPair encNat encNat) :=
  (snd encContext (encPair encOccurrence encUnary)).fst'.fst'.snd'

theorem noiseDraw_polytime : ComputableInPolyTime noiseDraw encInput encDrawData :=
  n_polytime.prod args_polytime

attribute [local irreducible] width modulus fieldWords partialPoint kernelM kernelH kernelDegree

theorem partialCore_polytime :
    ComputableInPolyTime partialCore encInput NativeKernelPartialMatrix.inputEncoding := by
  have hn := n_polytime
  have hm := kernelM_polytime.comp hn
  have hh := kernelH_polytime.comp hn
  have hk := width_polytime.comp hn
  have hM := modulus_polytime.comp hn
  have hx := (fst encContext (encPair encOccurrence encUnary)).snd'.snd'
  have hz := partialPoint_polytime.comp (hn.prod args_polytime.fst')
  unfold partialCore
  exact ((hk.prod hM).prod (hn.prod (hh.prod (hm.prod (hx.prod hz))))).prod
    (cutDegree_polytime.comp hn)

theorem lineCore_polytime : ComputableInPolyTime lineCore encInput NativeKernelOrdinarySlots.encInput := by
  have hn := n_polytime
  have hk := width_polytime.comp hn
  have hm := kernelM_polytime.comp hn
  have hM := modulus_polytime.comp hn
  have hw := fieldWords_polytime.comp hn
  unfold lineCore
  exact (((unary_to_binary.comp hn).prod hk).prod
    (unary_add' (unary_add' hm hm) (const 1))).prod (hM.prod (hw.prod args_polytime))

def coeffCount (puncture : Bool) (x : ℕ) : ℕ :=
  ((if puncture then cutDegree x else kernelDegree x)+1) * width x

theorem coeffCount_polytime (puncture : Bool) :
    ComputableInPolyTime (coeffCount puncture) encUnary encUnary := by
  cases puncture
  · exact unary_mul' (unary_add' kernelDegree_polytime (const 1)) width_polytime
  · exact unary_mul' (unary_add' cutDegree_polytime (const 1)) width_polytime

def slotsFor (b : Fin 3) (x : Input) : List ℕ :=
  match b.val with
  | 0 => NativeKernelOrdinarySlots.slots (lineCore x)
  | 1 => partialSlots (noiseDraw x)
  | _ => linkSlots (noiseDraw x)

attribute [local irreducible] partialSlots linkSlots NativeKernelOrdinarySlots.slots lineCore noiseDraw

theorem slotsFor_polytime (b : Fin 3) :
    ComputableInPolyTime (slotsFor b) encInput (encList encNat) := by
  fin_cases b
  · exact NativeKernelOrdinarySlots.slots_polytime.comp lineCore_polytime
  · exact partialSlots_polytime.comp noiseDraw_polytime
  · exact linkSlots_polytime.comp noiseDraw_polytime

def matrices (b : Fin 3) (x : Input) : NativeLegalLinearImage.Input :=
  match b.val with
  | 0 => (coeffCount false (n x),[],NativeKernelLineTable.kernelMatrix (n x))
  | 1 => (coeffCount true (n x),NativeKernelPartialMatrix.constraintMatrix (partialCore x),
      puncturedReadout (n x))
  | _ => (coeffCount false (n x),[],NativeKernelLinkTable.kernelLinkMatrix (n x))

attribute [local irreducible] NativeKernelLineTable.kernelMatrix NativeKernelLinkTable.kernelLinkMatrix
  NativeKernelPartialMatrix.constraintMatrix partialCore coeffCount NativeKernelBranchRows.partialReadout

theorem matrices_polytime (b : Fin 3) :
    ComputableInPolyTime (matrices b) encInput NativeLegalLinearImage.encInput := by
  fin_cases b
  · exact ((coeffCount_polytime false).comp n_polytime).prod
      ((const []).prod (NativeKernelLineTable.kernelMatrix_polytime.comp n_polytime))
  · exact ((coeffCount_polytime true).comp n_polytime).prod
      ((NativeKernelPartialMatrix.constraintMatrix_polytime.comp partialCore_polytime).prod
        (puncturedReadout_polytime.comp n_polytime))
  · exact ((coeffCount_polytime false).comp n_polytime).prod
      ((const []).prod (NativeKernelLinkTable.kernelLinkMatrix_polytime.comp n_polytime))

def makeView (b : Fin 3) (x : Input) : CoefficientView :=
  (x.1.1,x.2.2,slotsFor b x,matrices b x,x.2.1.2)

attribute [local irreducible] matrices slotsFor

theorem makeView_polytime (b : Fin 3) :
    ComputableInPolyTime (makeView b) encInput encCoefficientView := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  unfold makeView
  exact h.fst'.fst'.prod ((unary_to_binary.comp h.snd'.snd').prod
    ((slotsFor_polytime b).prod ((matrices_polytime b).prod h.snd'.fst'.snd')))

def view (x : Input) : CoefficientView :=
  if x.2.1.1.1 = 0 then makeView 0 x
  else if x.2.1.1.1 = 1 then makeView 1 x else makeView 2 x

attribute [local irreducible] makeView

theorem view_polytime : ComputableInPolyTime view encInput encCoefficientView := by
  have h : ComputableInPolyTime (fun x : Input => x.2.1.1.1) encInput encNat :=
    (snd encContext (encPair encOccurrence encUnary)).fst'.fst'.fst'
  unfold view
  simpa only [decide_eq_true_eq] using
    (decide_eq' h (const 0)).ite (makeView_polytime 0)
      ((decide_eq' h (const 1)).ite (makeView_polytime 1) (makeView_polytime 2))

def table (x : Context × List HaltingLCS.NativeRootMassArithmetic.Fraction) : List CoefficientView :=
  (HaltingLCS.NativeKernelDraws.draws (x.1.2.1,x.2)).zipIdx.map fun q => view (x.1,q)

attribute [local irreducible] HaltingLCS.NativeKernelDraws.draws view

theorem table_polytime : ComputableInPolyTime table (encPair encContext (encList encFrac))
    (encList encCoefficientView) := by
  let e := encPair encContext (encList encFrac)
  have hc := fst encContext (encList encFrac)
  have hd : ComputableInPolyTime
      (fun x : Context × List HaltingLCS.NativeRootMassArithmetic.Fraction =>
        HaltingLCS.NativeKernelDraws.draws (x.1.2.1,x.2))
      e HaltingLCS.NativeKernelDraws.encOccurrences :=
    HaltingLCS.NativeKernelDraws.draws_polytime.comp (hc.snd'.fst'.prod
      (snd encContext (encList encFrac)))
  have ht := (zipIdx encOccurrence).comp hd
  let q := encPair encOccurrence encUnary
  unfold table
  have hf : ComputableInPolyTime (fun x : (Context × List HaltingLCS.NativeRootMassArithmetic.Fraction) × (Occurrence × ℕ) =>
      view (x.1.1,x.2)) (encPair e q) encCoefficientView :=
    view_polytime.comp ((hc.comp (fst e q)).prod (snd e q))
  exact mapWithInput (f := fun x q => view (x.1,q)) ht hf

end HaltingLCS.NativeKernelViews

#print axioms HaltingLCS.NativeKernelViews.table_polytime
