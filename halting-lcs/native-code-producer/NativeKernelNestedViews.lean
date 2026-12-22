import NativeKernelViews
import NativeNestedDenseBinary
import NativeViewSlotLaw

/-! Two independent arithmetic instances of the kernel test. In the
second instance the input dimension is the exact ordered outer slot
count, and the checks are the computed orthogonal complement of that
outer legal image. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HaltingLCS.NativeKernelNestedViews

open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeLegalViewPackets
open HaltingLCS.NativeKernelCurveInputs (width width_polytime)
open HaltingLCS.NativeRootMassArithmetic (Fraction encFrac value)
open HaltingLCS.NativeBinarySelection (eRows)
open HaltingLCS.NativeNestedKernelInput (innerData encOrderedView OrderedView)
open NativeKernelViews (encContext Context)

def auxWidth (n : ℕ) : ℕ :=
  2 ^ (width n * (kernelM n + kernelM n + 2))

theorem auxWidth_polytime : ComputableInPolyTime auxWidth encUnary encNat := by
  exact binary_two_pow.comp (unary_mul' width_polytime
    (unary_add' (unary_add' kernelM_polytime kernelM_polytime) (const 2)))

theorem auxWidth_bound (n : ℕ) : auxWidth n ≤ NativeKernelResources.budget n :=
  NativeKernelResources.admits n (kernelM n + kernelM n + 2) le_rfl

theorem auxWidth_unary : ComputableInPolyTime auxWidth encUnary encUnary :=
  binary_to_unary_bounded auxWidth_polytime NativeKernelResources.budget_polytime auxWidth_bound

def globalCount (n : ℕ) : ℕ := n + auxWidth n

theorem globalCount_polytime : ComputableInPolyTime globalCount encUnary encNat :=
  binary_add' unary_to_binary auxWidth_polytime

def widths (views : List CoefficientView) : List ℕ :=
  views.map fun v => auxWidth v.2.2.1.length

theorem widths_polytime :
    ComputableInPolyTime widths (encList encCoefficientView) (encList encNat) := by
  have x : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  exact (ComputableInPolyTime.map (auxWidth_polytime.comp ((length_list encNat).comp x.snd'.snd'.fst')))

theorem widths_unary :
    ComputableInPolyTime widths (encList encCoefficientView) (encList encUnary) := by
  have x : ComputableInPolyTime (id : CoefficientView → CoefficientView)
      encCoefficientView encCoefficientView := id'
  exact (ComputableInPolyTime.map (auxWidth_unary.comp ((length_list encNat).comp x.snd'.snd'.fst')))

def uniform (n : ℕ) : List Fraction := List.replicate n (1,n)

theorem uniform_polytime : ComputableInPolyTime uniform encUnary (encList encFrac) :=
  replicate id' ((const 1).prod unary_to_binary)

def inputFor (x : CoefficientView) : Context × List Fraction :=
  let y := innerData x
  ((x.1,y.2.1.length,y.2.2.1),uniform y.2.1.length)

theorem inputFor_polytime : ComputableInPolyTime inputFor encCoefficientView
    (encPair encContext (encList encFrac)) := by
  have h := NativeNestedKernelInput.innerData_polytime
  have hn := (length_list encNat).comp h.snd'.fst'
  have hb : ComputableInPolyTime (fun v : CoefficientView => v.1) encCoefficientView encUnary :=
    fst _ _
  unfold inputFor
  exact (hb.prod (hn.prod h.snd'.snd'.fst')).prod (uniform_polytime.comp hn)

def mkWeight (w v : Fraction) : Fraction := (w.1 * v.1,w.2 * v.2)

theorem mkWeight_exact (w v : Fraction) : value (mkWeight w v) = value w * value v := by
  simp only [value,mkWeight,Nat.cast_mul,mul_div_mul_comm]

theorem mkWeight_polytime :
    ComputableInPolyTime (fun x : Fraction × Fraction => mkWeight x.1 x.2)
      (encPair encFrac encFrac) encFrac := by
  have x := fst encFrac encFrac
  have y := snd encFrac encFrac
  exact (binary_mul' x.fst' y.fst').prod (binary_mul' x.snd' y.snd')

abbrev Before := ((List ℕ × ℕ) × (ℕ × ℕ)) × (CoefficientView × CoefficientView)
def encBefore : Before ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) encNat) (encPair encUnary encUnary))
    (encPair encCoefficientView encCoefficientView)

def flattenView (x : Before) : CoefficientView :=
  let (oldW,oldN) := x.1.1
  let (outerKey,innerKey) := x.1.2
  let (outer,inner) := x.2
  let slots := inner.2.2.1.map
    (fun j => NativeNestedDenseNames.wired (((oldW,oldN),(outerKey,outer.2.2.1)),j))
  let w := mkWeight outer.2.2.2.2 inner.2.2.2.2
  (outer.1,innerKey,slots,inner.2.2.2.1,w)

theorem flattenView_polytime : ComputableInPolyTime flattenView encBefore encCoefficientView := by
  have x : ComputableInPolyTime (id : Before → Before) encBefore encBefore := id'
  have y := fst encBefore encNat
  have z := snd encBefore encNat
  have hconf := x.fst'.fst'.prod (x.fst'.snd'.fst'.prod x.snd'.fst'.snd'.snd'.fst')
  have hf : ComputableInPolyTime
      (fun p : Before × ℕ => NativeNestedDenseNames.wired
        ((p.1.1.1,(p.1.1.2.1,p.1.2.1.2.2.1)),p.2)) (encPair encBefore encNat) encNat :=
    NativeNestedDenseBinary.wired_polytime.comp ((hconf.comp y).prod z)
  have hs := mapWithInput
    (f := fun p j => NativeNestedDenseNames.wired ((p.1.1,(p.1.2.1,p.2.1.2.2.1)),j))
    x.snd'.snd'.snd'.snd'.fst' hf
  have hw := mkWeight_polytime.comp (x.snd'.fst'.snd'.snd'.snd'.snd'.prod
    x.snd'.snd'.snd'.snd'.snd'.snd')
  unfold flattenView
  exact x.snd'.fst'.fst'.prod ((unary_to_binary.comp x.fst'.snd'.snd').prod
    (hs.prod (x.snd'.snd'.snd'.snd'.snd'.fst'.prod hw)))

theorem flattenView_mass (x : Before) :
    value (flattenView x).2.2.2.2 = value x.2.1.2.2.2.2 * value x.2.2.2.2.2.2 :=
  mkWeight_exact _ _

abbrev Group := (List ℕ × ℕ) × (CoefficientView × ℕ)
def encGroup : Group ↪ List Bool :=
  encPair (encPair (encList encNat) encNat) (encPair encCoefficientView encUnary)

def group (x : Group) : List CoefficientView :=
  (NativeKernelViews.table (inputFor x.2.1)).map
    (fun v => flattenView ((x.1,(x.2.2,0)),(x.2.1,v)))

attribute [local irreducible] NativeKernelViews.table inputFor flattenView

theorem group_polytime :
    ComputableInPolyTime group encGroup (encList encCoefficientView) := by
  have x : ComputableInPolyTime (id : Group → Group) encGroup encGroup := id'
  have h := NativeKernelViews.table_polytime.comp (inputFor_polytime.comp x.snd'.fst')
  let y := fst encGroup encCoefficientView
  let v := snd encGroup encCoefficientView
  have hx := (x.comp y)
  have hargs := (hx.fst'.prod (hx.snd'.snd'.prod (const (encOut := encUnary) 0))).prod
    (hx.snd'.fst'.prod v)
  have hf : ComputableInPolyTime (fun p : Group × CoefficientView =>
      flattenView ((p.1.1,(p.1.2.2,0)),(p.1.2.1,p.2)))
      (encPair encGroup encCoefficientView) encCoefficientView :=
    flattenView_polytime.comp hargs
  exact mapWithInput (f := fun x v => flattenView ((x.1,(x.2.2,0)),(x.2.1,v))) h hf

abbrev Outer := ℕ × List CoefficientView
def encOuter : Outer ↪ List Bool := encPair encUnary (encList encCoefficientView)
def flattened (x : Outer) : List CoefficientView :=
  x.2.zipIdx.flatMap (fun v => group ((widths x.2,globalCount x.1),v))

theorem flattened_polytime :
    ComputableInPolyTime flattened encOuter (encList encCoefficientView) := by
  have x := fst encUnary (encList encCoefficientView)
  have vs := snd encUnary (encList encCoefficientView)
  let y := fst encOuter (encPair encCoefficientView encUnary)
  let z := snd encOuter (encPair encCoefficientView encUnary)
  have hs := (widths_polytime.comp vs).prod (globalCount_polytime.comp x)
  exact flatMapWithInput ((zipIdx encCoefficientView).comp vs)
    (group_polytime.comp ((hs.comp y).prod z))

def renumber (x : CoefficientView × ℕ) : CoefficientView :=
  (x.1.1,x.2,x.1.2.2)

theorem renumber_polytime : ComputableInPolyTime renumber (encPair encCoefficientView encUnary)
    encCoefficientView := by
  have v := fst encCoefficientView encUnary
  exact v.fst'.prod ((unary_to_binary.comp (snd encCoefficientView encUnary)).prod v.snd'.snd')

def shortTable (x : Outer) : List CoefficientView := (flattened x).zipIdx.map renumber

theorem shortTable_polytime : ComputableInPolyTime shortTable encOuter (encList encCoefficientView) :=
  (ComputableInPolyTime.map renumber_polytime).comp
    ((zipIdx encCoefficientView).comp flattened_polytime)

def denseNameCount (x : Outer) : ℕ := globalCount x.1 + (widths x.2).sum

theorem denseNameCount_polytime : ComputableInPolyTime denseNameCount encOuter encNat :=
  binary_add' (globalCount_polytime.comp (fst encUnary (encList encCoefficientView)))
    (binary_sum.comp (widths_polytime.comp (snd encUnary (encList encCoefficientView))))

def unarySum (w : List ℕ) : ℕ := w.sum

theorem unarySum_polytime : ComputableInPolyTime unarySum (encList encUnary) encUnary := by
  have hb := ComputableInPolyTime.map ((bitsReplicate false) :
    ComputableInPolyTime (fun n : ℕ => List.replicate n false) encUnary encBits)
  have hs := ((length_list encBool).comp bitsToList).comp (bitsFlatten hb)
  apply hs.of_enc_eq
  intro w
  suffices eq : ((w.map (fun n : ℕ => List.replicate n false)).flatten).length = w.sum by
    exact congrArg encUnary eq.symm
  induction w with
  | nil => rfl
  | cons h t ih => simp [ih]

theorem denseNameCount_unary : ComputableInPolyTime denseNameCount encOuter encUnary := by
  let v := snd encUnary (encList encCoefficientView)
  let n := fst encUnary (encList encCoefficientView)
  exact unary_add' (unary_add' n (auxWidth_unary.comp n))
    (unarySum_polytime.comp (widths_unary.comp v))

end HaltingLCS.NativeKernelNestedViews

#print axioms HaltingLCS.NativeKernelNestedViews.auxWidth_unary
#print axioms HaltingLCS.NativeKernelNestedViews.flattenView_polytime
#print axioms HaltingLCS.NativeKernelNestedViews.flattenView_mass

#print axioms HaltingLCS.NativeKernelNestedViews.shortTable_polytime
#print axioms HaltingLCS.NativeKernelNestedViews.denseNameCount_unary
