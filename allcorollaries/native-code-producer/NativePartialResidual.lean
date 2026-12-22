import NativeKernelPaddedInterpolation
import NativeConcreteKernelOrder
import Papers.LowTotalDegree.TupleNativeBinaryFieldMul
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Evaluate the actual partial-sum constraints on a coefficient
column's ordered evaluations. The only arithmetic is native
characteristic-two field addition and multiplication. -/
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace HaltingLCS.NativePartialResidual

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree.Tuple

abbrev FieldWord := List Bool
abbrev EvalWords := List FieldWord
abbrev FieldParams := ℕ × FieldWord
abbrev Input := FieldParams × (ℕ × (ℕ × (FieldWord × EvalWords)))
abbrev encEvalWords : EvalWords ↪ List Bool := encList encBits
def encInput : Input ↪ List Bool :=
  encPair (encPair encUnary encBits) (encPair encUnary (encPair encUnary (encPair encBits encEvalWords)))

def evalAt (x : Input) (j : ℕ) : FieldWord := x.2.2.2.2.getD j []

theorem evalAt_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => evalAt x.1 x.2)
      (encPair encInput encUnary) encBits := by
  have h := fst encInput encUnary
  exact listGetDWithInput h.snd'.snd'.snd'.snd' (snd encInput encUnary) []

def residualFirst (x : Input) : FieldWord :=
  nativeResidueAddition (evalAt x 1,nativeBinaryFieldMul (x.1.2,x.2.2.2.1,evalAt x 0))

theorem residualFirst_polytime : ComputableInPolyTime residualFirst encInput encBits := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have hv (j : ℕ) := evalAt_polytime.comp (h.prod (const j))
  exact bitsZipWithInput Bool.xor (hv 1)
    (nativeBinaryFieldMul_polytime.comp (h.fst'.snd'.prod (h.snd'.snd'.snd'.fst'.prod (hv 0))))

def residualEnd (x : Input) : FieldWord := evalAt x (1 + x.2.1)

theorem residualEnd_polytime : ComputableInPolyTime residualEnd encInput encBits := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  exact evalAt_polytime.comp (h.prod (unary_add' (const 1) h.snd'.fst'))

def partialBlock (x : Input) (t : ℕ) : EvalWords :=
  (List.range x.2.2.1).map fun a => evalAt x (2 + x.2.1 + t * x.2.2.1 + a)

theorem partialBlock_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => partialBlock p.1 p.2)
      (encPair encInput encUnary) encEvalWords := by
  let e := encPair encInput encUnary
  have h := fst encInput encUnary
  have hi := snd encInput encUnary
  let ea := encPair e encUnary
  have p := fst e encUnary
  have a := snd e encUnary
  have r := h.comp p
  have hbase := unary_add' (const 2) r.snd'.fst'
  have hoff := unary_mul' (hi.comp p) r.snd'.snd'.fst'
  exact mapWithInput (range.comp h.snd'.snd'.fst') (evalAt_polytime.comp
    (r.prod (unary_add' (unary_add' hbase hoff) a)))

def xorSum (w : ℕ) (xs : EvalWords) : FieldWord :=
  xs.foldl (List.zipWith Bool.xor) (List.replicate w false)

private theorem xorSum_le (xs : EvalWords) (acc : FieldWord) :
    (xs.foldl (List.zipWith Bool.xor) acc).length ≤ acc.length := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (by simp [List.length_zipWith])

theorem xorSum_polytime :
    ComputableInPolyTime (fun x : ℕ × EvalWords => xorSum x.1 x.2)
      (encPair encUnary encEvalWords) encBits := by
  let e := encPair encUnary encEvalWords
  have hw := fst encUnary encEvalWords
  have hxs := snd encUnary encEvalWords
  have hb : PolyBounded (fun x : ℕ × EvalWords => (e x).length) (fun x => x.1) := by
    simpa only [encUnary_apply, List.length_replicate] using hw.polyBounded_length
  refine foldlWith (encA := encBits) (encL := encEvalWords) (encB := encBits) (encP := encBool)
    (par := fun _ => true) (list := Prod.snd) (step := fun _ r p => r.zipWith Bool.xor p)
    (const true) hxs ((bitsReplicate false).comp hw) ?_ hb ?_
  · exact bitsZipWithInput Bool.xor (fst (encPair encBool encBits) encBits).snd'
      (snd (encPair encBool encBits) encBits)
  · intro x i _
    exact (xorSum_le (x.2.take i) (List.replicate x.1 false)).trans_eq (List.length_replicate ..)

def residualStep (x : Input) (t : ℕ) : FieldWord :=
  nativeResidueAddition (evalAt x (2+t),xorSum x.1.1 (partialBlock x t))

theorem residualStep_polytime :
    ComputableInPolyTime (fun p : Input × ℕ => residualStep p.1 p.2)
      (encPair encInput encUnary) encBits := by
  have h := fst encInput encUnary
  have j := snd encInput encUnary
  exact bitsZipWithInput Bool.xor (evalAt_polytime.comp (h.prod (unary_add' (const 2) j)))
    (xorSum_polytime.comp (h.fst'.fst'.prod partialBlock_polytime))

def residuals (x : Input) : EvalWords :=
  residualFirst x :: residualEnd x :: (List.range x.2.1).map (residualStep x)

theorem residuals_polytime : ComputableInPolyTime residuals encInput encEvalWords := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  exact residualFirst_polytime.cons' (residualEnd_polytime.cons'
    (mapWithInput (range.comp h.snd'.fst') residualStep_polytime))


noncomputable section

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView CVY
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativeFieldLabel Polynomial
open scoped BigOperators

set_option linter.unusedSectionVars false

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

section Field

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic]
  [Fact ((Modulus M).natDegree = k)]

private theorem fromDecode (v : Vector Bit k) (x : K M)
    (hx : residueDecode M v = x) : residueBoolWord v = wire M x := by
  rw [← hx]
  exact congrArg residueBoolWord (residueEncode_decode M (Fact.out) (Fact.out) v).symm

theorem wireInjective : Function.Injective (wire M) :=
  (residueBoolWord_injective k).comp (Function.LeftInverse.injective
    (residueDecode_encode M (Fact.out) (Fact.out)))

theorem zeroExact : List.replicate k false = wire M 0 :=
  (nativeBinaryZero_eq_residueBoolWord k).trans (fromDecode M _ _ (residueZero_decode M))

theorem addExact (a b : K M) :
    nativeResidueAddition (wire M a,wire M b) = wire M (a+b) := by
  unfold wire
  rw [nativeResidueAddition_exact]
  exact fromDecode M _ _ (by rw [residueAdd_decode,residueDecode_encode,residueDecode_encode])

theorem subExact (a b : K M) :
    nativeResidueAddition (wire M a,wire M b) = wire M (a-b) := by
  unfold wire
  rw [nativeResidueAddition_exact]
  let v := residueEncode M (Fact.out) (Fact.out) b
  have hn : residueNeg v = v := by
    apply Vector.ext
    intro j hj
    simp [residueNeg, ZMod.neg_eq_self_mod_two]
    rfl
  exact fromDecode M _ _ (by
    rw [residueAdd_decode,residueDecode_encode,sub_eq_add_neg]
    conv_rhs => rw [← residueDecode_encode M (Fact.out) (Fact.out) b,← residueNeg_decode]
    change a + residueDecode M v = a + residueDecode M (residueNeg v)
    rw [hn])

theorem mulExact (a b : K M) :
    nativeBinaryFieldMul (residueBoolWord M,wire M a,wire M b) = wire M (a*b) := by
  have hm : (Modulus M).Monic := Fact.out
  have hd : (Modulus M).degree = (k : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero,(Fact.out : (Modulus M).natDegree = k)]
  have hl := hm.coeff_natDegree
  rw [(Fact.out : (Modulus M).natDegree = k),polynomialFromWire_coeff,wireCoeff,
    dite_eq_left (Nat.lt_succ_self _)] at hl
  unfold wire
  rw [nativeBinaryFieldMul_exact]
  exact fromDecode M _ _ (by rw [residueMul_decode M _ _ hl hm hd,residueDecode_encode,residueDecode_encode])

private theorem foldXor_exact (a : K M) (xs : List (K M)) :
    (xs.map (wire M)).foldl (List.zipWith Bool.xor) (wire M a) = wire M (a + xs.sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,List.sum_cons]
    change (List.map (wire M) xs).foldl (List.zipWith Bool.xor)
      (nativeResidueAddition (wire M a,wire M x)) = _
    rw [addExact M,ih,add_assoc]

theorem xorSum_exact (xs : List (K M)) :
    xorSum k (xs.map (wire M)) = wire M xs.sum := by
  rw [xorSum,zeroExact M,foldXor_exact M,zero_add]

end Field

section Ordered

variable {h m : ℕ}

private theorem slot_x :
    (actualSlotIndex h m (.inl ())).val = 0 := rfl

private theorem slot_table (t : Fin (m+1)) :
    (actualSlotIndex h m (.inr (.inl t))).val = 1 + t.val := rfl

private theorem slot_grid (t : Fin m) (a : Fin h) :
    (actualSlotIndex h m (.inr (.inr (t,a)))).val = 2+m+t.val*h+a.val := by
  change 1 + (m+1 + (a.val + h*t.val)) = _
  rw [Nat.mul_comm h]
  omega

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

variable {k : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic]
  [Fact ((Modulus M).natDegree = k)]

def ordered (c : K M) (v : Fin (partialNodeCount h m) → K M) : Input :=
  ((k,residueBoolWord M),m,h,wire M c,List.ofFn (wire M ∘ v))

def residualEntries {A : Type} (r : Residual m → A) : List A :=
  r (.inl ()) :: r (.inr (.inl ())) :: List.ofFn (fun t : Fin m => r (.inr (.inr t)))

private theorem evalAt_ordered (c : K M) (v : Fin (partialNodeCount h m) → K M)
    (j : Fin (partialNodeCount h m)) :
    evalAt (ordered M c v) j.val = wire M (v j) := by
  rw [evalAt,ordered,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  rfl

private theorem ordered_block (c : K M) (v : Fin (partialNodeCount h m) → K M) (t : Fin m) :
    partialBlock (ordered M c v) t.val =
      List.ofFn (fun a : Fin h => wire M (v (actualSlotIndex h m (.inr (.inr (t,a)))))) := by
  change (List.range h).map (fun a => evalAt (ordered M c v) (2+m+t.val*h+a)) = _
  rw [range_as_ofFn]
  apply congrArg List.ofFn
  funext a
  rw [← slot_grid t a,evalAt_ordered]

/-- The native output has the exact ordered field residuals of the actual
check, before any binary readout or nullspace computation. -/
theorem residuals_exact (c : K M) (v : Fin (partialNodeCount h m) → K M) :
    residuals (ordered M c v) =
      residualEntries (fun r : Residual m =>
        wire M (residualMap c (v ∘ actualSlotIndex h m) r)) := by
  let y : PartialSlot (Fin h) m → K M := v ∘ actualSlotIndex h m
  have hx : evalAt (ordered M c v) 0 = wire M (y (.inl ())) := by
    rw [← slot_x (h := h) (m := m),evalAt_ordered]
    rfl
  have ht (t : Fin (m+1)) : evalAt (ordered M c v) (1+t.val) = wire M (y (.inr (.inl t))) := by
    rw [← slot_table (h := h) t,evalAt_ordered]
    rfl
  have hfirst : residualFirst (ordered M c v) =
      wire M (residualMap c y (.inl ())) := by
    have ht0 := ht 0
    change evalAt (ordered M c v) 1 = _ at ht0
    unfold residualFirst
    rw [hx,ht0]
    change nativeResidueAddition (wire M (y (.inr (.inl 0))),
      nativeBinaryFieldMul (residueBoolWord M,wire M c,wire M (y (.inl ())))) = _
    rw [mulExact M,subExact M]
    simp [residualMap]
  have hend : residualEnd (ordered M c v) =
      wire M (residualMap c y (.inr (.inl ()))) := by
    simpa [residualEnd,ordered,residualMap] using ht (Fin.last m)
  have hs (t : Fin m) : residualStep (ordered M c v) t.val =
      wire M (residualMap c y (.inr (.inr t))) := by
    have hts : evalAt (ordered M c v) (2+t.val) = wire M (y (.inr (.inl t.succ))) := by
      have he : 2+t.val = 1+t.succ.val := by simp; omega
      rw [he,ht]
    unfold residualStep
    rw [hts,ordered_block]
    have hf : xorSum k (List.ofFn (fun a : Fin h => wire M (y (.inr (.inr (t,a)))))) =
        wire M (∑ a : Fin h, y (.inr (.inr (t,a)))) := by
      simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using
        xorSum_exact M (List.ofFn (fun a : Fin h => y (.inr (.inr (t,a)))))
    change nativeResidueAddition (wire M (y (.inr (.inl t.succ))),xorSum k
      (List.ofFn (fun a : Fin h => wire M (y (.inr (.inr (t,a))))))) = _
    rw [hf,subExact M]
    simp [residualMap]
  change residualFirst (ordered M c v) :: residualEnd (ordered M c v) ::
    ((List.range m).map (fun t => residualStep (ordered M c v) t)) = _
  rw [hfirst,hend,range_as_ofFn]
  exact congrArg (fun l => wire M (residualMap c y (.inl ())) ::
    wire M (residualMap c y (.inr (.inl ()))) :: l)
    (congrArg (fun f : Fin m → FieldWord => List.ofFn f) (funext hs))

end Ordered

section Actual

abbrev ActualInput := NativeKernelPaddedInterpolation.Input × EvalWords
def encActual : ActualInput ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encInput encEvalWords

def actualResiduals (p : ActualInput) : EvalWords :=
  residuals (p.1.1,NativeKernelPaddedInterpolation.dimension p.1,
    NativeKernelPaddedInterpolation.side p.1,NativeKernelPaddedInterpolation.coefficientWord p.1,p.2)

theorem actualResiduals_polytime : ComputableInPolyTime actualResiduals encActual encEvalWords := by
  let e := NativeKernelPaddedInterpolation.encInput
  let p := fst e encEvalWords
  let q := snd e encEvalWords
  have hm : ComputableInPolyTime NativeKernelPaddedInterpolation.dimension e encUnary := by
    unfold e NativeKernelPaddedInterpolation.dimension NativeKernelPaddedInterpolation.encInput
    fun_prop
  have hh : ComputableInPolyTime NativeKernelPaddedInterpolation.side e encUnary := by
    unfold e NativeKernelPaddedInterpolation.side NativeKernelPaddedInterpolation.encInput
    fun_prop
  have hpar : ComputableInPolyTime (fun t : NativeKernelPaddedInterpolation.Input => t.1)
      e (encPair encUnary encBits) := by
    unfold e NativeKernelPaddedInterpolation.encInput NativeKernelPaddedInterpolation.encFieldParams
    fun_prop
  exact residuals_polytime.comp ((hpar.comp p).prod ((hm.comp p).prod ((hh.comp p).prod
    ((NativeKernelPaddedInterpolation.coefficientWord_polytime.comp p).prod q))))

variable {n : ℕ} (S : Selected n) (mat : List HaltingLCS.NativeCoefficientRows.Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

/-- No coefficient evaluation is supplied: the native input consists of raw
binary check rows, the point words and the ordered column evaluations. -/
theorem actualResiduals_exact (z : Pt Q (m₀+m₀)) (v : Fin (partialNodeCount h₀ m₀) → Q) :
    actualResiduals (NativeKernelPaddedInterpolation.fromActual S mat z,List.ofFn (wire S.modulus ∘ v)) =
      residualEntries (fun r : Residual m₀ =>
        wire S.modulus (residualMap (MvPolynomial.eval z (D).coeff) (v ∘ (D).order.symm) r)) := by
  unfold actualResiduals
  rw [NativeKernelPaddedInterpolation.coefficientWord_exact]
  exact residuals_exact S.modulus (MvPolynomial.eval z (D).coeff) v

theorem residualEntries_mem {A : Type} {m : ℕ} (f : Residual m → A) (a : A) :
    a ∈ residualEntries f ↔ ∃ r, f r = a := by
  constructor
  · simp only [residualEntries,List.mem_cons,List.mem_ofFn]
    rintro (h | h | ⟨j,h⟩)
    · exact ⟨.inl (),h.symm⟩
    · exact ⟨.inr (.inl ()),h.symm⟩
    · exact ⟨.inr (.inr j),h⟩
  · rintro ⟨r,rfl⟩
    rcases r with u | u | j
    · cases u
      simp [residualEntries]
    · cases u
      simp [residualEntries]
    · simp only [residualEntries,List.mem_cons,List.mem_ofFn]
      exact Or.inr (Or.inr ⟨j,rfl⟩)

theorem actualResiduals_zero_iff (z : Pt Q (m₀+m₀)) (v : Fin (partialNodeCount h₀ m₀) → Q) :
    (∀ w ∈ actualResiduals
      (NativeKernelPaddedInterpolation.fromActual S mat z,List.ofFn (wire S.modulus ∘ v)),
        w = List.replicate k₀ false) ↔ v ∈ (D).checkSpace z := by
  rw [actualResiduals_exact S mat z,zeroExact S.modulus]
  change _ ↔ residualMap (MvPolynomial.eval z (D).coeff) (v ∘ (D).order.symm) = 0
  constructor
  · intro h
    funext r
    apply wireInjective S.modulus
    apply h
    exact (residualEntries_mem _ _).mpr ⟨r,rfl⟩
  · intro h w hw
    obtain ⟨r,rfl⟩ := (residualEntries_mem _ _).mp hw
    rw [h]
    rfl

end Actual

end

end HaltingLCS.NativePartialResidual

#print axioms HaltingLCS.NativePartialResidual.residuals_polytime
#print axioms HaltingLCS.NativePartialResidual.residuals_exact

#print axioms HaltingLCS.NativePartialResidual.actualResiduals_polytime
#print axioms HaltingLCS.NativePartialResidual.actualResiduals_exact
#print axioms HaltingLCS.NativePartialResidual.actualResiduals_zero_iff
