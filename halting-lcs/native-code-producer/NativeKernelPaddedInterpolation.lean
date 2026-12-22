import NativeConcreteKernelSetup
import Papers.LowTotalDegree.ProjectionPCPFieldBitNativeLagrangeFactor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! Direct native evaluation of the actual zero-padded check polynomial.
The input carries only the emitted modulus, unary dimensions, raw Boolean
check rows, and the coefficient words of the query point. Lagrange weights
are calculated, not supplied. The sparse double sum uses only the original
row/column rectangle, including the prescribed zero rows. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelPaddedInterpolation

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativeLagrangeFactor
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel
open HaltingLCS.NativeBinarySelection HaltingLCS.NativeCoefficientRows

abbrev Word := List Bool
abbrev Words := List Word
abbrev FieldParams := ℕ × Word
def encFieldParams : FieldParams ↪ List Bool := encPair encUnary encBits
abbrev Input := FieldParams × (ℕ × (ℕ × (ℕ × (List Row × Words))))
abbrev encWords : Words ↪ List Bool := encList encBits
def encInput : Input ↪ List Bool :=
  encPair encFieldParams
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encWords encWords))))

def width (p : Input) := p.1.1
def modulusWord (p : Input) := p.1.2
def size (p : Input) := p.2.1
def side (p : Input) := p.2.2.1
def dimension (p : Input) := p.2.2.2.1
def checks (p : Input) := p.2.2.2.2.1
def point (p : Input) := p.2.2.2.2.2

private theorem widthP : ComputableInPolyTime width encInput encUnary := by
  unfold encInput encFieldParams width; fun_prop
private theorem modulusP : ComputableInPolyTime modulusWord encInput encBits := by
  unfold encInput encFieldParams modulusWord; fun_prop
private theorem sizeP : ComputableInPolyTime size encInput encUnary := by
  unfold encInput size; fun_prop
private theorem sideP : ComputableInPolyTime side encInput encUnary := by
  unfold encInput side; fun_prop
private theorem dimP : ComputableInPolyTime dimension encInput encUnary := by
  unfold encInput dimension; fun_prop
private theorem checksP : ComputableInPolyTime checks encInput encWords := by
  unfold encInput checks; fun_prop
private theorem pointP : ComputableInPolyTime point encInput encWords := by
  unfold encInput point; fun_prop

def foldStep (b : Bool) (p : FieldParams) (acc a : Word) : Word :=
  (if b then nativeBinaryFieldMul (p.2,a,acc)
    else nativeResidueAddition (a,acc)).take p.1

def foldInit (b : Bool) (k : ℕ) : Word :=
  if b then nativeBinaryOne k else List.replicate k false

def foldWords (b : Bool) (p : Input) (ws : Words) : Word :=
  ws.reverse.foldl (foldStep b p.1) (foldInit b (width p))

private theorem foldStep_polytime (b : Bool) :
    ComputableInPolyTime (fun q : (FieldParams × Word) × Word =>
      foldStep b q.1.1 q.1.2 q.2)
      (encPair (encPair encFieldParams encBits) encBits) encBits := by
  let p := fst (encPair encFieldParams encBits) encBits
  let a := snd (encPair encFieldParams encBits) encBits
  have hmul := nativeBinaryFieldMul_polytime.comp (p.fst'.snd'.prod (a.prod p.snd'))
  have hadd := bitsZipWithInput Bool.xor a p.snd'
  cases b
  · exact bitsTakeWithInput hadd p.fst'.fst'
  · exact bitsTakeWithInput hmul p.fst'.fst'

private theorem foldWords_length_le (b : Bool) (p : FieldParams)
    (ws : Words) (acc : Word) (h : acc.length ≤ p.1) :
    (ws.foldl (foldStep b p) acc).length ≤ p.1 := by
  induction ws generalizing acc with
  | nil => exact h
  | cons a ws ih => exact ih _ (List.length_take_le ..)

theorem foldWords_polytime (b : Bool) :
    ComputableInPolyTime (fun p : Input × Words => foldWords b p.1 p.2)
      (encPair encInput encWords) encBits := by
  let p := fst encInput encWords
  have hpar : ComputableInPolyTime (fun q : Input × Words => q.1.1)
      (encPair encInput encWords) encFieldParams := by
    unfold encInput; fun_prop
  have hwidth := widthP.comp p
  have hb : PolyBounded (fun q : Input × Words => (encPair encInput encWords q).length)
      (fun q => width q.1) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_def] using hwidth.polyBounded_length
  have hinit : ComputableInPolyTime (fun q : Input × Words => foldInit b (width q.1))
      (encPair encInput encWords) encBits := by
    cases b
    · exact (bitsReplicate false).comp hwidth
    · exact nativeBinaryOne_polytime.comp hwidth
  have hlist : ComputableInPolyTime (fun q : Input × Words => q.2.reverse)
      (encPair encInput encWords) encWords := by unfold encWords; fun_prop
  exact foldlWith (step := foldStep b) hpar hlist
    hinit (foldStep_polytime b) hb (fun q i _ => by
      simp only [encBits_apply]
      apply foldWords_length_le
      cases b <;> simp [foldInit,nativeBinaryOne,width])

def gridWords (p : Input) : Words :=
  (List.range (side p)).map (Cslib.BitString.lowBits (width p))

theorem gridWords_polytime : ComputableInPolyTime gridWords encInput encWords := by
  unfold gridWords encWords
  exact mapWithInput (f := fun p j => Cslib.BitString.lowBits (width p) j) (range.comp sideP)
    (bitsLow (widthP.comp (fst encInput encUnary)) (unary_to_binary.comp (snd encInput encUnary)))

def radixDigit (h i j : ℕ) : ℕ := (i / h ^ j) % h

def encDigit : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

theorem digit_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => radixDigit q.1 q.2.1 q.2.2)
      encDigit encNat := by
  let e := encPair encUnary encUnary
  have h := unary_to_binary.comp (fst encUnary e)
  have i := unary_to_binary.comp (snd encUnary e).fst'
  have j := (snd encUnary e).snd'
  exact binary_mod' (binary_div' i (binary_pow' h j)) h

abbrev BasisInput := Input × (ℕ × ℕ)
def encBasis : BasisInput ↪ List Bool := encPair encInput (encPair encUnary encUnary)

abbrev FactorInput := (ℕ × FieldParams) × (Word × Word × Word)
def encFactor : FactorInput ↪ List Bool :=
  encPair (encPair encUnary encFieldParams) (encPair encBits (encPair encBits encBits))

def factorWord (q : FactorInput) : Word :=
  if q.2.2.1 == q.2.2.2 then nativeBinaryOne q.1.2.1
  else nativeFactor ((q.1.1,q.1.2.2),q.2)

theorem factorWord_polytime : ComputableInPolyTime factorWord encFactor encBits := by
  let p := fst (encPair encUnary encFieldParams) (encPair encBits (encPair encBits encBits))
  let q := snd (encPair encUnary encFieldParams) (encPair encBits (encPair encBits encBits))
  exact (q.snd'.fst'.beq q.snd'.snd').ite (nativeBinaryOne_polytime.comp p.snd'.fst')
    (nativeFactor_polytime.comp ((p.fst'.prod p.snd'.snd').prod q))

abbrev AxisInput := (ℕ × FieldParams) × ((Word × Word) × Words)
def encAxis : AxisInput ↪ List Bool :=
  encPair (encPair encUnary encFieldParams) (encPair (encPair encBits encBits) encWords)

def axisFactors (q : AxisInput) : Words :=
  q.2.2.map (fun b => factorWord (q.1,q.2.1.1,q.2.1.2,b))

theorem axisFactors_polytime : ComputableInPolyTime axisFactors encAxis encWords := by
  let p := fst encAxis encBits
  let b := snd encAxis encBits
  have list : ComputableInPolyTime (fun q : AxisInput => q.2.2) encAxis encWords := by
    unfold encAxis; fun_prop
  apply mapWithInput (f := fun q b => factorWord (q.1,q.2.1.1,q.2.1.2,b)) list
  have ctx : ComputableInPolyTime (fun q : AxisInput => q.1) encAxis
      (encPair encUnary encFieldParams) := by unfold encAxis; fun_prop
  have args : ComputableInPolyTime (fun q : AxisInput => q.2.1) encAxis
      (encPair encBits encBits) := by unfold encAxis; fun_prop
  have a := args.comp p
  exact factorWord_polytime.comp ((ctx.comp p).prod (a.fst'.prod (a.snd'.prod b)))

/-- Second argument is `(coordinate offset, row/column index)`. -/
def axisArgs (q : BasisInput × ℕ) : AxisInput :=
  let p := q.1.1
  let j := q.2
  let v := (point p).getD (q.1.2.1 + j) []
  let a := Cslib.BitString.lowBits (width p) (radixDigit (side p) q.1.2.2 j)
  ((kernelTarget (size p), p.1), (v,a), gridWords p)

theorem axisArgs_polytime :
    ComputableInPolyTime axisArgs (encPair encBasis encUnary) encAxis := by
  let b := fst encBasis encUnary
  have p := b.fst'
  have j := snd encBasis encUnary
  have i := b.snd'.snd'
  have off := b.snd'.fst'
  have data : ComputableInPolyTime (fun q : Input => q.1) encInput encFieldParams := by
    unfold encInput; fun_prop
  have budget := kernelTarget_polytime.comp (sizeP.comp p)
  have v := listGetDWithInput (pointP.comp p) (unary_add' off j) []
  have a := bitsLow (widthP.comp p) (digit_polytime.comp ((sideP.comp p).prod (i.prod j)))
  exact (budget.prod (data.comp p)).prod ((v.prod a).prod (gridWords_polytime.comp p))

def axisWord (q : BasisInput × ℕ) : Word :=
  foldWords true q.1.1 (axisFactors (axisArgs q))

theorem axisWord_polytime :
    ComputableInPolyTime axisWord (encPair encBasis encUnary) encBits :=
  (foldWords_polytime true).comp ((fst encBasis encUnary).fst'.prod
    (axisFactors_polytime.comp axisArgs_polytime))

def basisWord (q : BasisInput) : Word :=
  foldWords true q.1 ((List.range (dimension q.1)).map (fun j => axisWord (q,j)))

theorem basisWord_polytime : ComputableInPolyTime basisWord encBasis encBits := by
  let p := fst encInput (encPair encUnary encUnary)
  exact (foldWords_polytime true).comp
    (p.prod (mapWithInput (f := fun q j => axisWord (q,j)) (range.comp (dimP.comp p)) axisWord_polytime))

abbrev RowInput := Input × ℕ
abbrev EntryInput := RowInput × ℕ
def encRow : RowInput ↪ List Bool := encPair encInput encUnary
def encEntry : EntryInput ↪ List Bool := encPair encRow encUnary

def entryWord (q : EntryInput) : Word :=
  let p := q.1.1
  if ((checks p).getD q.1.2 []).getD q.2 false then
    nativeBinaryFieldMul (modulusWord p, basisWord (p,0,q.1.2), basisWord (p,dimension p,q.2))
  else List.replicate (width p) false

theorem entryWord_polytime : ComputableInPolyTime entryWord encEntry encBits := by
  let r := fst encRow encUnary
  let p := r.fst'
  let i := r.snd'
  let j := snd encRow encUnary
  have test := listGetDWithInput
    (bitsToList.comp (listGetDWithInput (checksP.comp p) i [])) j false
  have l := basisWord_polytime.comp (p.prod ((const 0).prod i))
  have r := basisWord_polytime.comp (p.prod ((dimP.comp p).prod j))
  exact test.ite (nativeBinaryFieldMul_polytime.comp ((modulusP.comp p).prod (l.prod r)))
    ((bitsReplicate false).comp (widthP.comp p))

def rowEntries (q : RowInput) : Words :=
  (List.range (size q.1)).map (fun j => entryWord (q,j))

private theorem rowEntries_polytime : ComputableInPolyTime rowEntries encRow encWords :=
  mapWithInput (f := fun q j => entryWord (q,j))
    (range.comp (sizeP.comp (fst encInput encUnary))) entryWord_polytime

def rowWord (q : RowInput) : Word := foldWords false q.1 (rowEntries q)

theorem rowWord_polytime : ComputableInPolyTime rowWord encRow encBits :=
  (foldWords_polytime false).comp ((fst encInput encUnary).prod rowEntries_polytime)

def coefficientWord (p : Input) : Word :=
  foldWords false p ((List.range (size p)).map (fun i => rowWord (p,i)))

theorem coefficientWord_polytime :
    ComputableInPolyTime coefficientWord encInput encBits :=
  (foldWords_polytime false).comp (id'.prod (mapWithInput (f := fun p i => rowWord (p,i)) (range.comp sizeP) rowWord_polytime))


open Polynomial ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCSKernelSampler ProjectionPCPGrid
open scoped BigOperators

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

noncomputable section

section Arithmetic

variable {k : ℕ} (M : Vector Bit (k + 1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic]
  [Fact ((Modulus M).natDegree = k)]

private theorem modulusDegree : (Modulus M).degree = (k : WithBot ℕ) := by
  rw [degree_eq_natDegree (Fact.out : (Modulus M).Monic).ne_zero, (Fact.out : (Modulus M).natDegree = k)]

private theorem modulusLead : M.get (Fin.last k) = 1 := by
  have he := (show (Modulus M).Monic from Fact.out).coeff_natDegree
  rw [(Fact.out : (Modulus M).natDegree = k)] at he
  change (polynomialFromWire M.get).coeff k = 1 at he
  rwa [polynomialFromWire_coeff, wireCoeff, dite_eq_left (Nat.lt_succ_self _)] at he

private theorem wire_eq_of_decode (v : Vector Bit k) (x : K M)
    (hv : residueDecode M v = x) : residueBoolWord v = wire M x := by
  rw [← hv]
  exact congrArg residueBoolWord (residueEncode_decode M (Fact.out) (Fact.out) v).symm

private theorem zeroWire : List.replicate k false = wire M 0 := by
  exact (nativeBinaryZero_eq_residueBoolWord k).trans (wire_eq_of_decode M _ _ (residueZero_decode M))

private theorem oneWire (hk : 0 < k) : nativeBinaryOne k = wire M 1 :=
  (nativeBinaryOne_eq_residueBoolWord k).trans (wire_eq_of_decode M _ _ (residueOne_decode M hk))

private theorem mulWire (a b : K M) :
    nativeBinaryFieldMul (residueBoolWord M,wire M a,wire M b) = wire M (a*b) := by
  unfold wire
  rw [nativeBinaryFieldMul_exact]
  exact wire_eq_of_decode M _ _ (by
    rw [residueMul_decode M _ _ (modulusLead M) (Fact.out) (modulusDegree M),
      residueDecode_encode,residueDecode_encode])

private theorem addWire (a b : K M) :
    nativeResidueAddition (wire M a,wire M b) = wire M (a+b) := by
  unfold wire
  rw [nativeResidueAddition_exact]
  exact wire_eq_of_decode M _ _ (by rw [residueAdd_decode,residueDecode_encode,residueDecode_encode])

private theorem wire_injective : Function.Injective (wire M) :=
  (residueBoolWord_injective k).comp (Function.LeftInverse.injective
    (residueDecode_encode M (Fact.out) (Fact.out)))

private theorem wire_length (x : K M) : (wire M x).length = k := by simp [wire,residueBoolWord]

private theorem foldAddExact (p : Input) (hw : width p = k) (xs : List (K M)) :
    foldWords false p (xs.map (wire M)) = wire M xs.sum := by
  unfold foldWords
  rw [List.foldl_reverse]
  induction xs with
  | nil => exact (congrArg (fun u => List.replicate u false) hw).trans (zeroWire M)
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.foldr_cons,ih]
    simp only [foldStep,Bool.false_eq_true,ite_false]
    rw [addWire, show p.1.1 = k from hw, List.take_of_length_le (wire_length M _).le]

private theorem foldMulExact (p : Input) (hw : width p = k) (hm : modulusWord p = residueBoolWord M)
    (hk : 0 < k) (xs : List (K M)) :
    foldWords true p (xs.map (wire M)) = wire M xs.prod := by
  unfold foldWords
  rw [List.foldl_reverse]
  induction xs with
  | nil => exact (congrArg nativeBinaryOne hw).trans (oneWire M hk)
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,List.foldr_cons,ih]
    simp only [foldStep,ite_true]
    rw [show p.1.2 = residueBoolWord M from hm,mulWire,
      show p.1.1 = k from hw,List.take_of_length_le (wire_length M _).le]

private theorem factorWireExact (hk : 0 < k) (budget : ℕ) (hb : 2^k ≤ nativeLayoutFieldBudget budget)
    (v a b : K M) :
    factorWord ((budget,k,residueBoolWord M),wire M v,wire M a,wire M b) =
      wire M (if a = b then 1 else (a-b)⁻¹ * (v-b)) := by
  by_cases hab : a = b
  · subst b
    simpa only [factorWord,beq_self_eq_true,ite_true] using oneWire M hk
  · have hn : wire M a ≠ wire M b := (wire_injective M).ne hab
    simp only [factorWord,beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,ite_false,ite_eq_right hab]
    change nativeFactor ((budget,residueBoolWord M),wire M v,wire M a,wire M b) = _
    unfold wire
    rw [nativeFactor_exact hb]
    exact wire_eq_of_decode M _ _ (by
      rw [residueFactor_decode M _ _ _ hk (modulusLead M) (Fact.out) (modulusDegree M),
        residueDecode_encode,residueDecode_encode,residueDecode_encode,div_eq_mul_inv,mul_comm])

/-- Public arithmetic interface for the native honest prefix and tag
folds. These are the same field operations and width-truncated folds
used by the padded coefficient evaluator. -/
theorem wire_add (a b : K M) :
    nativeResidueAddition (wire M a,wire M b) = wire M (a+b) :=
  addWire M a b

theorem wire_mul (a b : K M) :
    nativeBinaryFieldMul (residueBoolWord M,wire M a,wire M b) = wire M (a*b) :=
  mulWire M a b

theorem foldWords_add_exact (p : Input) (hw : width p = k) (xs : List (K M)) :
    foldWords false p (xs.map (wire M)) = wire M xs.sum :=
  foldAddExact M p hw xs

theorem foldWords_mul_exact (p : Input) (hw : width p = k) (hm : modulusWord p = residueBoolWord M)
    (hk : 0 < k) (xs : List (K M)) :
    foldWords true p (xs.map (wire M)) = wire M xs.prod :=
  foldMulExact M p hw hm hk xs

theorem factorWord_exact (hk : 0 < k) (budget : ℕ) (hb : 2^k ≤ nativeLayoutFieldBudget budget)
    (v a b : K M) :
    factorWord ((budget,k,residueBoolWord M),wire M v,wire M a,wire M b) =
      wire M (if a = b then 1 else (a-b)⁻¹ * (v-b)) :=
  factorWireExact M hk budget hb v a b

end Arithmetic

section GridFormula
variable {F I J : Type} [Field F] [Algebra Bit F] [Fintype I] [Fintype J]
  {h m : ℕ}

private theorem sum_embedding {T U : Type} [Fintype T] [Fintype U]
    (f : T ↪ U) (g : U → F) (hz : ∀ x ∉ Set.range f, g x = 0) :
    (∑ u, g u) = ∑ t, g (f t) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  apply hz
  rintro ⟨t,rfl⟩
  exact hu (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)

/-- Padding contributes zero at every unused grid node, even at arbitrary
off-grid points of evaluation. Hence only the original rectangle is needed. -/
theorem eval_honestCoef_sparse
    (e : Fin h → F) (row : I ↪ Grid h m) (col : J ↪ Grid h m)
    (A : I → J → Bit) (x y : Fin m → F) :
    MvPolynomial.eval (Fin.addCases x y) (honestCoef e row col A) =
      ∑ j, ∑ i, (algebraMap Bit F (A i j) * MvPolynomial.eval x (basisGrid e (row i))) *
        MvPolynomial.eval y (basisGrid e (col j)) := by
  classical
  simp only [honestCoef,matrixInterpolate,map_sum,map_mul,eval_gridLeft,eval_gridRight,
    interpolate,MvPolynomial.eval_C]
  rw [sum_embedding col (fun b => (∑ a, paddedMatrix row col A a b *
    MvPolynomial.eval x (basisGrid e a)) * MvPolynomial.eval y (basisGrid e b))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [sum_embedding row (fun a => paddedMatrix row col A a (col j) *
      MvPolynomial.eval x (basisGrid e a))]
    · simp only [paddedMatrix_row,paddedInput_at,Finset.sum_mul]
    · intro a ha
      rw [paddedMatrix_off row col A a (col j) ha,zero_mul]
  · intro b hb
    have hz (a : Grid h m) : paddedMatrix (F := F) row col A a b = 0 := by
      unfold paddedMatrix
      apply Finset.sum_eq_zero
      intro i _
      rw [paddedInput_off col (A i) b hb,ite_self]
    simp only [hz,zero_mul,Finset.sum_const_zero]

private theorem eval_honestCoef_sparse_rowFirst
    (e : Fin h → F) (row : I ↪ Grid h m) (col : J ↪ Grid h m)
    (A : I → J → Bit) (x y : Fin m → F) :
    MvPolynomial.eval (Fin.addCases x y) (honestCoef e row col A) =
      ∑ i, ∑ j, if A i j = 1 then MvPolynomial.eval x (basisGrid e (row i)) *
        MvPolynomial.eval y (basisGrid e (col j)) else 0 := by
  rw [eval_honestCoef_sparse,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) (A i j) with h | h <;> simp [h]

private theorem eval_basisAxis_product (e : Fin h → F) (z : Fin m → F)
    (x : Fin h) (j : Fin m) :
    MvPolynomial.eval z (basisAxis e x j) =
      ∏ b, if x = b then 1 else (e x-e b)⁻¹ * (z j-e b) := by
  classical
  simp only [basisAxis,map_prod, ProjectionPCPGrid.factor,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,map_sub]
  rw [show (Finset.univ : Finset (Fin h)).erase x = Finset.univ.filter (fun b => b ≠ x) by
    ext b; simp, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases h : x = b
  · simp [h]
  · simp [h,Ne.symm h]

end GridFormula

section Actual

set_option backward.isDefEq.respectTransparency true

open NativeConcreteKernelSetup

variable {n : ℕ} (S : Selected n) (mat : List Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

local notation "D" => actual S mat

def fromActual (z : Fin (m₀+m₀) → Q) : Input :=
  ((k₀,residueBoolWord S.modulus),n,h₀,m₀,mat,List.ofFn (fun i => wire S.modulus (z i)))

private theorem budget_admitted : 2^k₀ ≤ nativeLayoutFieldBudget (kernelTarget n) := by
  have h := (order_lt_double (kernelTarget n)).le
  change 2^k₀ ≤ 2 * max 2 (kernelTarget n) at h
  exact h.trans (by
    unfold nativeLayoutFieldBudget
    have hm : max 2 (kernelTarget n) ≤ kernelTarget n + 2 := max_le (by omega) (by omega)
    omega)

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

private theorem gridWire (b : Fin h₀) :
    Cslib.BitString.lowBits k₀ b.val = wire S.modulus ((D).grid b) := by
  have hs : h₀ ≤ Fintype.card Q := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective ((D).grid : Fin h₀ → Q) (D).grid.injective
  have he : (D).grid = firstLabels S.modulus hs := rfl
  rw [he]
  exact (firstLabels_wire S.modulus hs b).symm

private theorem gridWordsExact (z : Fin (m₀+m₀) → Q) :
    gridWords (fromActual S mat z) = List.ofFn (fun b : Fin h₀ => wire S.modulus ((D).grid b)) := by
  change (List.range h₀).map (Cslib.BitString.lowBits k₀) = _
  rw [range_as_ofFn]
  apply congrArg List.ofFn
  funext b
  exact gridWire S mat b

private theorem placeDigit (i : Fin n) (j : Fin m₀) :
    radixDigit h₀ i.val j.val = (place i j).val := rfl

private theorem foldProdOfFn (z : Fin (m₀+m₀) → Q) {s : ℕ} (a : Fin s → Q) :
    foldWords true (fromActual S mat z) (List.ofFn (fun j => wire S.modulus (a j))) =
      wire S.modulus (∏ j, a j) := by
  simpa only [List.map_ofFn,Function.comp_def,List.prod_ofFn] using
    foldMulExact S.modulus (fromActual S mat z) rfl rfl (fieldWidth_pos _) (List.ofFn a)

private theorem foldSumOfFn (z : Fin (m₀+m₀) → Q) {s : ℕ} (a : Fin s → Q) :
    foldWords false (fromActual S mat z) (List.ofFn (fun j => wire S.modulus (a j))) =
      wire S.modulus (∑ j, a j) := by
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using
    foldAddExact S.modulus (fromActual S mat z) rfl (List.ofFn a)

private theorem axisWordExact (z : Fin (m₀+m₀) → Q) (w : Fin m₀ → Q)
    (off : ℕ) (i : Fin n) (j : Fin m₀)
    (hp : (point (fromActual S mat z)).getD (off+j.val) [] = wire S.modulus (w j)) :
    axisWord ((fromActual S mat z,off,i.val),j.val) =
      wire S.modulus (MvPolynomial.eval w (basisAxis (D).grid (place i j) j)) := by
  rw [axisWord,eval_basisAxis_product]
  have hh :
      axisArgs ((fromActual S mat z,off,i.val),j.val) =
        ((kernelTarget n,k₀,residueBoolWord S.modulus),
          (wire S.modulus (w j),wire S.modulus ((D).grid (place i j))),
          List.ofFn (fun b : Fin h₀ => wire S.modulus ((D).grid b))) := by
    unfold axisArgs
    dsimp only
    rw [hp,gridWordsExact]
    have hd := gridWire S mat (place i j)
    rw [← placeDigit] at hd
    exact congrArg (fun a => ((kernelTarget n,k₀,residueBoolWord S.modulus),
      (wire S.modulus (w j),a),List.ofFn (fun b : Fin h₀ => wire S.modulus ((D).grid b)))) hd
  rw [hh]
  unfold axisFactors
  simp only [List.map_ofFn,Function.comp_def]
  let a (b : Fin h₀) : Q :=
    if place i j = b then 1 else
      ((D).grid (place i j)-(D).grid b)⁻¹ * (w j-(D).grid b)
  have he (b : Fin h₀) :
      factorWord ((kernelTarget n,k₀,residueBoolWord S.modulus),
        wire S.modulus (w j),wire S.modulus ((D).grid (place i j)),wire S.modulus ((D).grid b)) =
      wire S.modulus (a b) := by
    rw [factorWireExact S.modulus (fieldWidth_pos _) _ (budget_admitted (n := n))]
    by_cases hb : place i j = b
    · simp [a,hb]
    · simp [a,hb,(D).grid.injective.ne hb]
  simp only [he]
  exact foldProdOfFn S mat z a

private theorem basisWordExact (z : Fin (m₀+m₀) → Q) (w : Fin m₀ → Q)
    (off : ℕ) (i : Fin n)
    (hp : ∀ j : Fin m₀, (point (fromActual S mat z)).getD (off+j.val) [] = wire S.modulus (w j)) :
    basisWord (fromActual S mat z,off,i.val) =
      wire S.modulus (MvPolynomial.eval w (basisGrid (D).grid (place i))) := by
  rw [basisWord,basisGrid,map_prod]
  change foldWords true (fromActual S mat z)
    ((List.range m₀).map fun j => axisWord ((fromActual S mat z,off,i.val),j)) = _
  rw [range_as_ofFn]
  simp only [fun j : Fin m₀ => axisWordExact S mat z w off i j (hp j)]
  exact foldProdOfFn S mat z _

private theorem getLeft (x y : Fin m₀ → Q) (j : Fin m₀) :
    (point (fromActual S mat (Fin.addCases x y))).getD (0+j.val) [] = wire S.modulus (x j) := by
  rw [zero_add]
  change (List.ofFn _).getD j.val [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt.trans_le (Nat.le_add_right m₀ m₀)),List.getElem_ofFn]
  exact congrArg (wire S.modulus) (Fin.addCases_left j)

private theorem getRight (x y : Fin m₀ → Q) (j : Fin m₀) :
    (point (fromActual S mat (Fin.addCases x y))).getD (m₀+j.val) [] = wire S.modulus (y j) := by
  change (List.ofFn _).getD (m₀+j.val) [] = _
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  exact congrArg (wire S.modulus) (Fin.addCases_right j)

private theorem entryWordExact (x y : Fin m₀ → Q) (i j : Fin n) :
    entryWord ((fromActual S mat (Fin.addCases x y),i.val),j.val) =
      wire S.modulus (if (D).matrix i j = 1 then
        MvPolynomial.eval x (basisGrid (D).grid (place i)) *
        MvPolynomial.eval y (basisGrid (D).grid (place j)) else 0) := by
  let z : Fin (m₀+m₀) → Q := Fin.addCases x y
  let b := ((mat.getD i.val []).getD j.val false)
  have he : (D).matrix i j = bitValue b := rfl
  have hl := basisWordExact S mat z x 0 i (getLeft S mat x y)
  have hr := basisWordExact S mat z y m₀ j (getRight S mat x y)
  change (if b then nativeBinaryFieldMul (residueBoolWord S.modulus,
    basisWord (fromActual S mat z,0,i.val),basisWord (fromActual S mat z,m₀,j.val))
    else List.replicate k₀ false) = _
  rw [hl,hr,he]
  cases b
  · simpa [bitValue] using zeroWire S.modulus
  · simpa [bitValue] using mulWire S.modulus
      (MvPolynomial.eval x (basisGrid (D).grid (place i)))
      (MvPolynomial.eval y (basisGrid (D).grid (place j)))

private theorem rowWordExact (x y : Fin m₀ → Q) (i : Fin n) :
    rowWord (fromActual S mat (Fin.addCases x y),i.val) =
      wire S.modulus (∑ j, if (D).matrix i j = 1 then
        MvPolynomial.eval x (basisGrid (D).grid (place i)) *
        MvPolynomial.eval y (basisGrid (D).grid (place j)) else 0) := by
  let z : Fin (m₀+m₀) → Q := Fin.addCases x y
  change foldWords false (fromActual S mat z)
    ((List.range n).map fun j => entryWord ((fromActual S mat z,i.val),j)) = _
  rw [range_as_ofFn]
  let a (j : Fin n) : Q := if (D).matrix i j = 1 then
    MvPolynomial.eval x (basisGrid (D).grid (place i)) *
    MvPolynomial.eval y (basisGrid (D).grid (place j)) else 0
  have hp (j : Fin n) :
      entryWord ((fromActual S mat z,i.val),j.val) = wire S.modulus (a j) :=
    entryWordExact S mat x y i j
  have hl := congrArg (fun f : Fin n → Word => List.ofFn f) (funext hp)
  rw [hl]
  exact foldSumOfFn S mat z a

private def rowValue (x y : Fin m₀ → Q) (i : Fin n) : Q :=
  ∑ j, if (D).matrix i j = 1 then
      MvPolynomial.eval x (basisGrid (D).grid (place i)) *
      MvPolynomial.eval y (basisGrid (D).grid (place j)) else 0

set_option maxHeartbeats 750000 in
private theorem eval_actual_sparse (x y : Fin m₀ → Q) :
    MvPolynomial.eval (Fin.addCases x y) (D).coeff = ∑ i, rowValue S mat x y i := by
  have hf := eval_honestCoef_sparse_rowFirst (D).grid (D).row (D).col (D).matrix x y
  have hrow : (D).row = (place : Fin n ↪ Grid h₀ m₀) := rfl
  have hcol : (D).col = (place : Fin n ↪ Grid h₀ m₀) := rfl
  change MvPolynomial.eval (Fin.addCases x y) (D).coeff = _ at hf
  rw [hrow,hcol] at hf
  exact hf

private theorem coefficientWord_split_sum (x y : Fin m₀ → Q) :
    coefficientWord (fromActual S mat (Fin.addCases x y)) =
      wire S.modulus (∑ i, rowValue S mat x y i) := by
  let z : Fin (m₀+m₀) → Q := Fin.addCases x y
  let p : Input := fromActual S mat z
  let a : Fin n → Q := rowValue S mat x y
  have hs : foldWords false p (List.ofFn (fun i : Fin n => wire S.modulus (a i))) =
      wire S.modulus (∑ i, a i) := foldSumOfFn S mat z a
  have hp (i : Fin n) : rowWord (p,i.val) = wire S.modulus (a i) :=
    rowWordExact S mat x y i
  have hl : (List.range n).map (fun i => rowWord (p,i)) =
      List.ofFn (fun i : Fin n => wire S.modulus (a i)) :=
    (range_as_ofFn _).trans (congrArg (fun f : Fin n → Word => List.ofFn f) (funext hp))
  change foldWords false p ((List.range n).map fun i => rowWord (p,i)) = wire S.modulus (∑ i, a i)
  exact (congrArg (foldWords false p) hl).trans hs

private theorem coefficientWord_split (x y : Fin m₀ → Q) :
    coefficientWord (fromActual S mat (Fin.addCases x y)) =
      wire S.modulus (MvPolynomial.eval (Fin.addCases x y) (D).coeff) :=
  (coefficientWord_split_sum S mat x y).trans
    (congrArg (wire S.modulus) (eval_actual_sparse S mat x y).symm)

/-- Exact at every point, not only at grid points. All choices use the
actually emitted modulus and the actual consecutive residue labels. -/
theorem coefficientWord_exact (z : Fin (m₀+m₀) → Q) :
    coefficientWord (fromActual S mat z) = wire S.modulus (MvPolynomial.eval z (D).coeff) := by
  let x : Fin m₀ → Q := fun j => z (j.castAdd m₀)
  let y : Fin m₀ → Q := fun j => z (j.natAdd m₀)
  have he : z = (fun j => Fin.addCases x y j) := by
    funext a
    refine Fin.addCases (motive := fun a => z a = Fin.addCases x y a) ?_ ?_ a
    · intro j
      rw [Fin.addCases_left]
    · intro j
      rw [Fin.addCases_right]
  calc
    coefficientWord (fromActual S mat z) = coefficientWord (fromActual S mat (fun j => Fin.addCases x y j)) :=
      congrArg (fun v => coefficientWord (fromActual S mat v)) he
    _ = wire S.modulus (MvPolynomial.eval (Fin.addCases x y) (D).coeff) :=
      coefficientWord_split S mat x y
    _ = wire S.modulus (MvPolynomial.eval z (D).coeff) :=
      congrArg (fun v => wire S.modulus (MvPolynomial.eval v (D).coeff)) he.symm

end Actual

end
end HaltingLCS.NativeKernelPaddedInterpolation

#print axioms HaltingLCS.NativeKernelPaddedInterpolation.coefficientWord_polytime
#print axioms HaltingLCS.NativeKernelPaddedInterpolation.coefficientWord_exact
