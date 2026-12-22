import NativePartialResidual
import NativeKernelLinePower

/-! Binary constraint matrix for the actual first-layer punctured partial
view. Coefficient columns are ordered by polynomial degree, then residue
coordinate; rows are ordered by partial residual occurrence, then residue
coordinate. The coefficient check itself is calculated from the raw matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelPartialMatrix

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple ProjectionPCPFieldBitNativeColumns
open HaltingLCS.NativeKernelLinePower

abbrev Core := NativeKernelPaddedInterpolation.Input
abbrev Input := Core × ℕ
def encCore : Core ↪ List Bool := NativeKernelPaddedInterpolation.encInput
def inputEncoding : Input ↪ List Bool := encPair encCore encUnary

abbrev Index := ℕ × ℕ
def encIndex : Index ↪ List Bool := encPair encUnary encUnary
abbrev Words := List (List Bool)
abbrev encWords : Words ↪ List Bool := encList encBits

def width (p : Input) : ℕ := p.1.1.1
def side (p : Input) : ℕ := NativeKernelPaddedInterpolation.side p.1
def dim (p : Input) : ℕ := NativeKernelPaddedInterpolation.dimension p.1

private theorem widthP : ComputableInPolyTime width inputEncoding encUnary := by
  unfold width inputEncoding encCore NativeKernelPaddedInterpolation.encInput
    NativeKernelPaddedInterpolation.encFieldParams
  fun_prop
private theorem sideP : ComputableInPolyTime side inputEncoding encUnary := by
  unfold side inputEncoding encCore NativeKernelPaddedInterpolation.encInput
    NativeKernelPaddedInterpolation.side
  fun_prop
private theorem dimP : ComputableInPolyTime dim inputEncoding encUnary := by
  unfold dim inputEncoding encCore NativeKernelPaddedInterpolation.encInput
    NativeKernelPaddedInterpolation.dimension
  fun_prop
private theorem paramsP : ComputableInPolyTime (fun p : Input => p.1.1) inputEncoding fieldPEncoding := by
  unfold inputEncoding encCore NativeKernelPaddedInterpolation.encInput
    NativeKernelPaddedInterpolation.encFieldParams fieldPEncoding
  fun_prop

def nodeCount (p : Input) : ℕ := (2 + dim p) + dim p * side p
theorem nodeCount_polytime : ComputableInPolyTime nodeCount inputEncoding encUnary :=
  unary_add' (unary_add' (const 2) dimP) (unary_mul' dimP sideP)

def rowCount (p : Input) : ℕ := (2 + dim p) * width p
theorem rowCount_polytime : ComputableInPolyTime rowCount inputEncoding encUnary :=
  unary_mul' (unary_add' (const 2) dimP) widthP

def indices (p : Input) : List Index :=
  (List.range (p.2+1)).flatMap (fun d => (List.range (width p)).map (fun j => (d,j)))

theorem indices_polytime : ComputableInPolyTime indices inputEncoding (encList encIndex) := by
  let p := fst inputEncoding encUnary
  let e := encPair inputEncoding encUnary
  let outer := fst e encUnary
  let j := snd e encUnary
  have h : ComputableInPolyTime (fun r : Input × ℕ =>
      (List.range (width r.1)).map (fun j => (r.2,j))) e (encList encIndex) :=
    mapWithInput (f := fun r j => (r.2,j)) (range.comp (widthP.comp p)) (outer.snd'.prod j)
  exact flatMapWithInput (f := fun p d => (List.range (width p)).map (fun j => (d,j)))
    (range.comp (unary_add' (snd encCore encUnary) (const 1))) h

abbrev EvalInput := (Input × Index) × ℕ
def encColumn : (Input × Index) ↪ List Bool := encPair inputEncoding encIndex
def encEval : EvalInput ↪ List Bool := encPair encColumn encUnary

def nodeEval (p : EvalInput) : List Bool :=
  let inp := p.1.1
  let e := Cslib.BitString.lowBits (width inp) p.2
  column ((inp.1.1,nativePower ((inp.1.1,e),p.1.2.1)),p.1.2.2)

theorem nodeEval_polytime : ComputableInPolyTime nodeEval encEval encBits := by
  let q := fst encColumn encUnary
  let a := snd encColumn encUnary
  let p := q.fst'
  have hpar := paramsP.comp p
  have hz := bitsLow (widthP.comp p) (unary_to_binary.comp a)
  have hp := nativePower_polytime.comp ((hpar.prod hz).prod q.snd'.fst')
  exact column_polytime.comp ((hpar.prod hp).prod q.snd'.snd')

def nodeEvals (p : Input × Index) : Words :=
  (List.range (nodeCount p.1)).map (fun j => nodeEval (p,j))

theorem nodeEvals_polytime : ComputableInPolyTime nodeEvals encColumn encWords :=
  mapWithInput (f := fun p j => nodeEval (p,j))
    (range.comp (nodeCount_polytime.comp (fst inputEncoding encIndex))) nodeEval_polytime

def constraintColumn (p : Input × Index) : List Bool :=
  (NativePartialResidual.actualResiduals (p.1.1,nodeEvals p)).flatten

theorem constraintColumn_polytime : ComputableInPolyTime constraintColumn encColumn encBits := by
  let p := fst inputEncoding encIndex
  exact bitsFlatten (NativePartialResidual.actualResiduals_polytime.comp (p.fst'.prod nodeEvals_polytime))

def constraintColumns (p : Input) : Words :=
  (indices p).map (fun j => constraintColumn (p,j))

theorem constraintColumns_polytime : ComputableInPolyTime constraintColumns inputEncoding encWords :=
  mapWithInput (f := fun p j => constraintColumn (p,j)) indices_polytime constraintColumn_polytime

def rowAt (p : Words × ℕ) : List Bool := p.1.map (fun c => c.getD p.2 false)

theorem rowAt_polytime : ComputableInPolyTime rowAt (encPair encWords encUnary) encBits := by
  let e := encPair encWords encUnary
  let p := fst e encBits
  let c := snd e encBits
  exact mapToBitsWithInput (f := fun p c => c.getD p.2 false) (fst encWords encUnary)
    (listGetDWithInput (bitsToList.comp c) p.snd' false)

def transpose (p : ℕ × Words) : Words := (List.range p.1).map (fun i => rowAt (p.2,i))

theorem transpose_polytime : ComputableInPolyTime transpose (encPair encUnary encWords) encWords := by
  let e := encPair encUnary encWords
  let p := fst e encUnary
  let i := snd e encUnary
  exact mapWithInput (f := fun p i => rowAt (p.2,i)) (range.comp (fst encUnary encWords))
    (rowAt_polytime.comp (p.snd'.prod i))

def constraintMatrix (p : Input) : Words := transpose (rowCount p,constraintColumns p)

theorem constraintMatrix_polytime :
    ComputableInPolyTime constraintMatrix inputEncoding encWords :=
  transpose_polytime.comp (rowCount_polytime.prod constraintColumns_polytime)


noncomputable section

open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativePartialResidual HaltingLCS.NativeFieldMasks
open HaltingLCSKernelSampler HaltingLCSCodeView CVY
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel Polynomial
open scoped BigOperators

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem range_flatMap_ofFn {A : Type} {d : ℕ} (f : ℕ → List A) :
    (List.range d).flatMap f = (List.ofFn (fun i : Fin d => f i.val)).flatten := by
  rw [List.flatMap_def,range_as_ofFn]

private theorem flatten_product {A : Type} {a b : ℕ} (f : Fin a × Fin b → A) :
    ((List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f (i,j))).flatten =
      List.ofFn (f ∘ finProdFinEquiv.symm) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*b+j.val < a*b) :
      (⟨i.val*b+j.val,h⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*b+j.val = j.val+b*i.val
    ac_rfl
  change f (i,j) = f (finProdFinEquiv.symm ⟨_,_⟩)
  rw [he,Equiv.symm_apply_apply]

section Actual

variable {n : ℕ} (S : Selected n) (mat : List HaltingLCS.NativeCoefficientRows.Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def fromActual (z : Pt Q (m₀+m₀)) (d : ℕ) : Input :=
  (NativeKernelPaddedInterpolation.fromActual S mat z,d)

private theorem wireDecode (v : Vector Bit k₀) :
    residueBoolWord v = wire S.modulus (residueDecode S.modulus v) := by
  unfold wire
  exact congrArg residueBoolWord (residueEncode_decode S.modulus S.monic S.degree v).symm

private theorem powerExact (z : Q) (d : ℕ) :
    nativePower (((k₀,residueBoolWord S.modulus),wire S.modulus z),d) =
      wire S.modulus (z^d) := by
  let v := residueEncode S.modulus S.monic S.degree z
  have hpow : nativePower (((k₀,residueBoolWord S.modulus),wire S.modulus z),d) =
      residueBoolWord (NativeKernelLinePower.residuePower S.modulus v d) := nativePower_exact S.modulus v d
  have hm : (Modulus S.modulus).Monic := S.monic
  have hd : (Modulus S.modulus).degree = (k₀ : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero,S.degree]
  have hl := hm.coeff_natDegree
  rw [S.degree,polynomialFromWire_coeff,wireCoeff,dite_eq_left (Nat.lt_succ_self _)] at hl
  rw [hpow,wireDecode S,residuePower_decode S.modulus v (fieldWidth_pos _) hl hm hd,
    show residueDecode S.modulus v = z from residueDecode_encode S.modulus S.monic S.degree z]

private theorem nodeWire (i : Fin (partialNodeCount h₀ m₀)) :
    Cslib.BitString.lowBits k₀ i.val = wire S.modulus ((D₀).nodes i) := by
  have hs : partialNodeCount h₀ m₀ ≤ Fintype.card Q := Nat.le_of_lt (D₀).punctured
  have he : (D₀).nodes = firstLabels S.modulus hs := rfl
  rw [he]
  exact (firstLabels_wire S.modulus hs i).symm

def coefficientMonomial {d : ℕ} (a : Fin (d+1) × Fin k₀) : Polynomial Q :=
  monomial a.1.val (residueDecode S.modulus (basisVector a.2))

private theorem nodeEvalExact (z : Pt Q (m₀+m₀)) {d : ℕ}
    (a : Fin (d+1) × Fin k₀) (i : Fin (partialNodeCount h₀ m₀)) :
    nodeEval ((fromActual S mat z d,a.1.val,a.2.val),i.val) =
      wire S.modulus ((coefficientMonomial S a).eval ((D₀).nodes i)) := by
  change column ((((k₀,residueBoolWord S.modulus),
    nativePower (((k₀,residueBoolWord S.modulus),Cslib.BitString.lowBits k₀ i.val),a.1.val)),
      a.2.val)) = _
  rw [nodeWire S mat i,powerExact S]
  unfold column
  rw [basisWord_exact a.2,wireDecode S,mulExact]
  rw [coefficientMonomial,eval_monomial]

private theorem nodeEvalsExact (z : Pt Q (m₀+m₀)) {d : ℕ}
    (a : Fin (d+1) × Fin k₀) :
    nodeEvals (fromActual S mat z d,a.1.val,a.2.val) =
      List.ofFn (fun i : Fin (partialNodeCount h₀ m₀) =>
        wire S.modulus ((coefficientMonomial S a).eval ((D₀).nodes i))) := by
  unfold nodeEvals
  have hcount : nodeCount (fromActual S mat z d) = partialNodeCount h₀ m₀ := by
    change 2+m₀+m₀*h₀ = _
    rw [partialNodeCount_eq]
    omega
  rw [hcount,range_as_ofFn]
  apply congrArg List.ofFn
  funext i
  exact nodeEvalExact S mat z a i

def actualColumn (z : Pt Q (m₀+m₀)) {d : ℕ} (a : Fin (d+1) × Fin k₀) : List Bool :=
  (residualEntries (fun r : Residual m₀ => wire S.modulus
    (residualMap (MvPolynomial.eval z (D₀).coeff)
      (fun s => (coefficientMonomial S a).eval ((D₀).nodes ((D₀).order.symm s))) r))).flatten

theorem constraintColumn_exact (z : Pt Q (m₀+m₀)) {d : ℕ} (a : Fin (d+1) × Fin k₀) :
    constraintColumn (fromActual S mat z d,a.1.val,a.2.val) = actualColumn S mat z a := by
  unfold constraintColumn
  rw [nodeEvalsExact S mat z a]
  change (actualResiduals (NativeKernelPaddedInterpolation.fromActual S mat z,
    List.ofFn (wire S.modulus ∘ fun i => (coefficientMonomial S a).eval ((D₀).nodes i)))).flatten = _
  rw [actualResiduals_exact S mat z]
  rfl

private theorem indicesExact (z : Pt Q (m₀+m₀)) (d : ℕ) :
    indices (fromActual S mat z d) =
      List.ofFn ((fun a : Fin (d+1) × Fin k₀ => (a.1.val,a.2.val)) ∘ finProdFinEquiv.symm) := by
  change (List.range (d+1)).flatMap (fun j => (List.range k₀).map (fun b => (j,b))) = _
  rw [range_flatMap_ofFn]
  have he (i : Fin (d+1)) :
      (List.range k₀).map (fun b => (i.val,b)) = List.ofFn (fun j : Fin k₀ => (i.val,j.val)) :=
    range_as_ofFn _
  simp only [he]
  exact flatten_product (fun a : Fin (d+1) × Fin k₀ => (a.1.val,a.2.val))

theorem constraintColumns_exact (z : Pt Q (m₀+m₀)) (d : ℕ) :
    constraintColumns (fromActual S mat z d) =
      List.ofFn ((actualColumn S mat z (d := d)) ∘ finProdFinEquiv.symm) := by
  unfold constraintColumns
  rw [indicesExact S mat z d,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  exact constraintColumn_exact S mat z (finProdFinEquiv.symm a)

theorem constraintMatrix_exact (z : Pt Q (m₀+m₀)) (d : ℕ) :
    constraintMatrix (fromActual S mat z d) =
      (List.range ((2+m₀)*k₀)).map (fun r =>
        List.ofFn (fun i : Fin ((d+1)*k₀) =>
          (actualColumn S mat z (finProdFinEquiv.symm i)).getD r false)) := by
  unfold constraintMatrix transpose
  rw [constraintColumns_exact S mat z d]
  change (List.range ((2+m₀)*k₀)).map _ = _
  simp only [rowAt,List.map_ofFn,Function.comp_def]

end Actual
end

end HaltingLCS.NativeKernelPartialMatrix

#print axioms HaltingLCS.NativeKernelPartialMatrix.constraintMatrix_polytime

#print axioms HaltingLCS.NativeKernelPartialMatrix.constraintMatrix_exact
