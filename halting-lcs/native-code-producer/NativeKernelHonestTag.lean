import NativeKernelPaddedInterpolation
import NativePartialResidual

/-! One native scalar Lagrange interpolation over the actual honest tags.
The supplied occurrence array is the X slice followed by all P_t slices.
It returns the honest polynomial value at any tag, also off the tag grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestTag

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open Tuple
open HaltingLCS.NativeFieldMasks
open HaltingLCS.NativeKernelPaddedInterpolation

abbrev Core := NativeKernelPaddedInterpolation.Input
abbrev Input := Core × (List Bool × List (List Bool))
def inputEncoding : Input ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encInput (encPair encBits encWords)

private theorem widthP : ComputableInPolyTime width NativeKernelPaddedInterpolation.encInput encUnary := by
  unfold width NativeKernelPaddedInterpolation.encInput encFieldParams
  fun_prop
private theorem sizeP : ComputableInPolyTime size NativeKernelPaddedInterpolation.encInput encUnary := by
  unfold size NativeKernelPaddedInterpolation.encInput
  fun_prop
private theorem dimP : ComputableInPolyTime dimension NativeKernelPaddedInterpolation.encInput encUnary := by
  unfold dimension NativeKernelPaddedInterpolation.encInput
  fun_prop
private theorem paramsP : ComputableInPolyTime (fun p : Core => p.1)
    NativeKernelPaddedInterpolation.encInput encFieldParams := by
  unfold NativeKernelPaddedInterpolation.encInput
  fun_prop

def tagCount (p : Input) : ℕ := 1 + (dimension p.1 + 1)

theorem tagCount_polytime : ComputableInPolyTime tagCount inputEncoding encUnary :=
  unary_add' (const 1) (unary_add' (dimP.comp
    (fst NativeKernelPaddedInterpolation.encInput (encPair encBits encWords))) (const 1))

abbrev TermInput := Input × ℕ
def encTerm : TermInput ↪ List Bool := encPair inputEncoding encUnary

def tagFactor (p : TermInput × ℕ) : List Bool :=
  let x := p.1.1
  factorWord ((kernelTarget (size x.1),x.1.1),x.2.1,
    Cslib.BitString.lowBits (width x.1) p.1.2,Cslib.BitString.lowBits (width x.1) p.2)

theorem tagFactor_polytime : ComputableInPolyTime tagFactor (encPair encTerm encUnary) encBits := by
  let t := fst encTerm encUnary
  let p := t.fst'
  let x := p.fst'
  let a := t.snd'
  let b := snd encTerm encUnary
  have hk := widthP.comp x
  have hbudget := kernelTarget_polytime.comp (sizeP.comp x)
  have ha := bitsLow hk (unary_to_binary.comp a)
  have hb := bitsLow hk (unary_to_binary.comp b)
  exact factorWord_polytime.comp ((hbudget.prod (paramsP.comp x)).prod (p.snd'.fst'.prod (ha.prod hb)))

def tagFactors (p : TermInput) : List (List Bool) :=
  (List.range (tagCount p.1)).map (fun b => tagFactor (p,b))

theorem tagFactors_polytime : ComputableInPolyTime tagFactors encTerm encWords :=
  mapWithInput (f := fun p b => tagFactor (p,b))
    (range.comp (tagCount_polytime.comp (fst inputEncoding encUnary))) tagFactor_polytime

def tagWeight (p : TermInput) : List Bool := foldWords true p.1.1 (tagFactors p)

theorem tagWeight_polytime : ComputableInPolyTime tagWeight encTerm encBits :=
  (foldWords_polytime true).comp ((fst inputEncoding encUnary).fst'.prod tagFactors_polytime)

def tagTerm (p : TermInput) : List Bool :=
  nativeBinaryFieldMul (p.1.1.1.2,tagWeight p,p.1.2.2.getD p.2 [])

theorem tagTerm_polytime : ComputableInPolyTime tagTerm encTerm encBits := by
  let p := fst inputEncoding encUnary
  let i := snd inputEncoding encUnary
  have h := (paramsP.comp p.fst').snd'
  have q := listGetDWithInput p.snd'.snd' i []
  exact nativeBinaryFieldMul_polytime.comp (h.prod (tagWeight_polytime.prod q))

def tagTerms (p : Input) : List (List Bool) :=
  (List.range (tagCount p)).map (fun b => tagTerm (p,b))

theorem tagTerms_polytime : ComputableInPolyTime tagTerms inputEncoding encWords :=
  mapWithInput (f := fun p b => tagTerm (p,b)) (range.comp tagCount_polytime) tagTerm_polytime

def tagWord (p : Input) : List Bool := foldWords false p.1 (tagTerms p)

theorem tagWord_polytime : ComputableInPolyTime tagWord inputEncoding encBits :=
  (foldWords_polytime false).comp
    ((fst NativeKernelPaddedInterpolation.encInput (encPair encBits encWords)).prod tagTerms_polytime)


noncomputable section

open HaltingLCSKernelSampler HaltingLCSCodeView CVY
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open ProjectionPCPFieldBitNativeCodec
open scoped BigOperators Classical

local notation "Bit" => ZMod 2
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

section Recipe

variable {F T : Type} [Field F] [Fintype T] {m : ℕ}

theorem tagBasis_scalar (gamma : T → F) (a : F) (x y : Pt F m) (t : T) :
    MvPolynomial.eval (tagged a x y) (tagBasis gamma t) =
      ∏ u : T, if t = u then 1 else (gamma t - gamma u)⁻¹ * (a - gamma u) := by
  classical
  simp only [tagBasis,map_prod,map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X,
    tagged,Fin.cons_zero]
  rw [show (Finset.univ : Finset T).erase t = Finset.univ.filter (fun u => u ≠ t) by
    ext u; simp,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro u _
  by_cases he : t = u
  · simp [he]
  · simp [he,Ne.symm he]

theorem tagLinear_scalar (gamma : T → F) (a : F) (x y : Pt F m) (P : T → RowCol F m) :
    MvPolynomial.eval (tagged a x y) (tagLinear gamma P) =
      ∑ t : T, (∏ u : T, if t = u then 1 else (gamma t - gamma u)⁻¹ * (a - gamma u)) *
        MvPolynomial.eval (Fin.addCases x y) (P t) := by
  change MvPolynomial.eval (tagged a x y)
    (∑ t, tagBasis gamma t * MvPolynomial.rename Fin.succ (P t)) = _
  simp only [map_sum,map_mul,tagBasis_scalar,MvPolynomial.eval_rename]
  rfl

end Recipe

section Actual

variable {n : ℕ} (S : Selected n) (mat : List HaltingLCS.NativeCoefficientRows.Row)

local notation "k₀" => fieldWidth (kernelTarget n)
local notation "m₀" => Chosen.gridDimension n
local notation "q₀" => (1+(m₀+1))
local notation "Q" => K S.modulus
local notation "D₀" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def tags (i : Fin q₀) : Q := (D₀).gamma ((actualTagIndex m₀).symm i)

private theorem tags_injective : Function.Injective (tags S mat) :=
  (D₀).gamma.injective.comp (actualTagIndex m₀).symm.injective

private theorem tagWire (i : Fin q₀) :
    Cslib.BitString.lowBits k₀ i.val = wire S.modulus (tags S mat i) := by
  have hs : q₀ ≤ Fintype.card Q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (tags S mat) (tags_injective S mat)
  have he : (D₀).gamma = (actualTagIndex m₀).toEmbedding.trans (firstLabels S.modulus hs) := rfl
  unfold tags
  rw [he]
  change _ = wire S.modulus (firstLabels S.modulus hs ((actualTagIndex m₀) ((actualTagIndex m₀).symm i)))
  rw [Equiv.apply_symm_apply,firstLabels_wire]

private theorem budget_admitted : 2^k₀ ≤ nativeLayoutFieldBudget (kernelTarget n) := by
  have h := (order_lt_double (kernelTarget n)).le
  change 2^k₀ ≤ 2 * max 2 (kernelTarget n) at h
  exact h.trans (by
    unfold nativeLayoutFieldBudget
    have hm : max 2 (kernelTarget n) ≤ kernelTarget n + 2 := max_le (by omega) (by omega)
    omega)

def fromActual (z : Pt Q (m₀+m₀)) (a : Q) (slices : Fin q₀ → Q) : Input :=
  (NativeKernelPaddedInterpolation.fromActual S mat z, wire S.modulus a,
    List.ofFn (wire S.modulus ∘ slices))

def factorValue (a : Q) (i j : Fin q₀) : Q :=
  if i = j then 1 else (tags S mat i - tags S mat j)⁻¹ * (a - tags S mat j)

private theorem tagFactor_exact (z : Pt Q (m₀+m₀)) (a : Q) (slices : Fin q₀ → Q)
    (i j : Fin q₀) :
    tagFactor ((fromActual S mat z a slices,i.val),j.val) =
      wire S.modulus (factorValue S mat a i j) := by
  change factorWord ((kernelTarget n,k₀,residueBoolWord S.modulus),wire S.modulus a,
    Cslib.BitString.lowBits k₀ i.val,Cslib.BitString.lowBits k₀ j.val) = _
  rw [tagWire S mat i,tagWire S mat j,factorWord_exact S.modulus (fieldWidth_pos _) _ (budget_admitted (n := n))]
  unfold factorValue
  by_cases he : i = j
  · simp [he]
  · simp [he,(tags_injective S mat).ne he]

def weightValue (a : Q) (i : Fin q₀) : Q := ∏ j, factorValue S mat a i j

private theorem tagWeight_exact (z : Pt Q (m₀+m₀)) (a : Q) (slices : Fin q₀ → Q)
    (i : Fin q₀) :
    tagWeight (fromActual S mat z a slices,i.val) = wire S.modulus (weightValue S mat a i) := by
  let p := NativeKernelPaddedInterpolation.fromActual S mat z
  let f : Fin q₀ → Q := factorValue S mat a i
  have hs : foldWords true p (List.ofFn (fun j => wire S.modulus (f j))) =
      wire S.modulus (∏ j, f j) := by
    simpa only [List.map_ofFn,Function.comp_def,List.prod_ofFn] using
      foldWords_mul_exact S.modulus p rfl rfl (fieldWidth_pos _) (List.ofFn f)
  have he (j : Fin q₀) : tagFactor ((fromActual S mat z a slices,i.val),j.val) = wire S.modulus (f j) :=
    tagFactor_exact S mat z a slices i j
  have hl : (List.range q₀).map (fun j => tagFactor ((fromActual S mat z a slices,i.val),j)) = _ :=
    (range_as_ofFn _).trans (congrArg (fun g : Fin q₀ → List Bool => List.ofFn g) (funext he))
  exact (congrArg (foldWords true p) hl).trans hs

private theorem tagTerm_exact (z : Pt Q (m₀+m₀)) (a : Q) (slices : Fin q₀ → Q)
    (i : Fin q₀) :
    tagTerm (fromActual S mat z a slices,i.val) =
      wire S.modulus (weightValue S mat a i * slices i) := by
  unfold tagTerm
  rw [tagWeight_exact S mat z a slices i]
  change nativeBinaryFieldMul (residueBoolWord S.modulus,wire S.modulus (weightValue S mat a i),
    (List.ofFn (wire S.modulus ∘ slices)).getD i.val []) = _
  have hi : i.val < (List.ofFn (wire S.modulus ∘ slices)).length := by
    simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
  exact wire_mul S.modulus _ _

theorem tagWord_exact (z : Pt Q (m₀+m₀)) (a : Q) (slices : Fin q₀ → Q) :
    tagWord (fromActual S mat z a slices) =
      wire S.modulus (∑ i, weightValue S mat a i * slices i) := by
  let p := NativeKernelPaddedInterpolation.fromActual S mat z
  let f (i : Fin q₀) : Q := weightValue S mat a i * slices i
  have hs : foldWords false p (List.ofFn (fun i => wire S.modulus (f i))) =
      wire S.modulus (∑ i, f i) := by
    simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using
      foldWords_add_exact S.modulus p rfl (List.ofFn f)
  have he (i : Fin q₀) : tagTerm (fromActual S mat z a slices,i.val) = wire S.modulus (f i) :=
    tagTerm_exact S mat z a slices i
  have hl : (List.range q₀).map (fun i => tagTerm (fromActual S mat z a slices,i)) = _ :=
    (range_as_ofFn _).trans (congrArg (fun g : Fin q₀ → List Bool => List.ofFn g) (funext he))
  exact (congrArg (foldWords false p) hl).trans hs

def actualSlices (u v : Pt Q m₀) (x : Fin n → Bit) (i : Fin q₀) : Q :=
  MvPolynomial.eval (Fin.addCases u v)
    (honestSliceLinear (D₀).grid (D₀).row (D₀).col (D₀).matrix x ((actualTagIndex m₀).symm i))

private theorem weightValue_tag (a : Q) (i : Fin q₀) :
    weightValue S mat a i =
      ∏ t : HonestTag m₀, if (actualTagIndex m₀).symm i = t then 1 else
        ((D₀).gamma ((actualTagIndex m₀).symm i)-(D₀).gamma t)⁻¹ * (a-(D₀).gamma t) := by
  unfold weightValue
  apply Fintype.prod_equiv (actualTagIndex m₀).symm
  intro j
  unfold factorValue tags
  by_cases h : i = j
  · simp [h]
  · simp [h,(actualTagIndex m₀).symm.injective.ne h]

/-- With each occurrence supplied by the native X and P_t compilers, the
tag compiler computes the actual honest proof value at any tagged point. -/
theorem honestTag_exact (a : Q) (u v : Pt Q m₀) (x : Fin n → Bit) :
    tagWord (fromActual S mat (Fin.addCases u v) a (actualSlices S mat u v x)) =
      wire S.modulus (MvPolynomial.eval (tagged a u v)
        (honestPolynomial (D₀).grid (D₀).gamma (D₀).row (D₀).col (D₀).matrix x)) := by
  rw [tagWord_exact]
  apply congrArg (wire S.modulus)
  change (∑ i, weightValue S mat a i * actualSlices S mat u v x i) =
    MvPolynomial.eval (tagged a u v) (tagLinear (D₀).gamma
      (honestSliceLinear (D₀).grid (D₀).row (D₀).col (D₀).matrix x))
  rw [tagLinear_scalar]
  apply Fintype.sum_equiv (actualTagIndex m₀).symm
  intro i
  rw [weightValue_tag S mat]
  unfold actualSlices
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  by_cases he : (actualTagIndex m₀).symm i = t <;> simp [he]

end Actual
end

end HaltingLCS.NativeKernelHonestTag

#print axioms HaltingLCS.NativeKernelHonestTag.tagWord_polytime

#print axioms HaltingLCS.NativeKernelHonestTag.honestTag_exact
