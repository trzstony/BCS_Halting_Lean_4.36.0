import NativeKernelPaddedInterpolation
import NativeCVYDenseLocations
import Papers.LowTotalDegree.BCSHalting.CVYBitPerfect

/-! Evaluate the real CVY sparse grid interpolation at a native point,
using the already checked native field operations and Lagrange factors.
Only original bit values, grid labels and the query point are inputs;
the interpolation coefficients are computed, not supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeCVYHonestGrid

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY Tuple
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode
open NativeKernelPaddedInterpolation
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYDenseLocations
open HaltingLCS.NativeBinarySelection (rowVec bitValue)
open scoped BigOperators

abbrev Geometry := (ℕ × FieldParams) × (Words × List PointWords)
def encGeometry : Geometry ↪ List Bool :=
  encPair (encPair encUnary encFieldParams) (encPair encWords (encList pointWordsEncoding))
abbrev Input := Geometry × (List Bool × PointWords)
def encInput : Input ↪ List Bool := encPair encGeometry (encPair encBits pointWordsEncoding)

def frame (p : Input) : NativeKernelPaddedInterpolation.Input := (p.1.1.2,0,0,0,[],[])

theorem frame_polytime :
    ComputableInPolyTime frame encInput NativeKernelPaddedInterpolation.encInput := by
  let p := fst encGeometry (encPair encBits pointWordsEncoding)
  exact p.fst'.snd'.prod (const (0,0,0,[],[]))

abbrev GridRow := Input × ℕ
def encGridRow : GridRow ↪ List Bool := encPair encInput encUnary
abbrev GridAxis := GridRow × ℕ
def encGridAxis : GridAxis ↪ List Bool := encPair encGridRow encUnary

def axisRequest (p : GridAxis) : AxisInput :=
  let g := p.1.1.1
  let a := g.2.2.getD p.1.2 []
  let x := p.1.1.2.2
  (g.1,(x.getD p.2 [], a.getD p.2 []),g.2.1)

theorem axisRequest_polytime : ComputableInPolyTime axisRequest encGridAxis encAxis := by
  let j := snd encGridRow encUnary
  let r := fst encGridRow encUnary
  let p := r.fst'
  let g := p.fst'
  have a := listGetDWithInput g.snd'.snd' r.snd' []
  have x := listGetDWithInput p.snd'.snd' j []
  exact g.fst'.prod ((x.prod (listGetDWithInput a j [])).prod g.snd'.fst')

def axisValue (p : GridAxis) : Word :=
  foldWords true (frame p.1.1) (axisFactors (axisRequest p))

theorem axisValue_polytime : ComputableInPolyTime axisValue encGridAxis encBits := by
  let p := (fst encGridRow encUnary).fst'
  exact (foldWords_polytime true).comp ((frame_polytime.comp p).prod
    (axisFactors_polytime.comp axisRequest_polytime))

def basisValues (p : GridRow) : Words :=
  (List.range p.1.2.2.length).map (fun j => axisValue (p,j))

theorem basisValues_polytime : ComputableInPolyTime basisValues encGridRow encWords := by
  let p := fst encInput encUnary
  have h := (length_list encBits).comp p.snd'.snd'
  exact mapWithInput (f := fun p j => axisValue (p,j)) (unary_range' h) axisValue_polytime

def basisValue (p : GridRow) : Word := foldWords true (frame p.1) (basisValues p)

theorem basisValue_polytime : ComputableInPolyTime basisValue encGridRow encBits :=
  (foldWords_polytime true).comp ((frame_polytime.comp (fst encInput encUnary)).prod basisValues_polytime)

def termValue (p : GridRow) : Word :=
  if p.1.2.1.getD p.2 false then basisValue p
  else foldWords false (frame p.1) []

theorem termValue_polytime : ComputableInPolyTime termValue encGridRow encBits := by
  let p := fst encInput encUnary
  let i := snd encInput encUnary
  exact (bitsGetDWithInput p.snd'.fst' i false).ite basisValue_polytime
    ((foldWords_polytime false).comp ((frame_polytime.comp p).prod (const [])))

def termValues (p : Input) : Words :=
  (List.range p.1.2.2.length).map (fun i => termValue (p,i))

theorem termValues_polytime : ComputableInPolyTime termValues encInput encWords := by
  let e := fst encGeometry (encPair encBits pointWordsEncoding)
  have h := (length_list pointWordsEncoding).comp e.snd'.snd'
  exact mapWithInput (f := fun p i => termValue (p,i)) (unary_range' h) termValue_polytime

def gridWord (p : Input) : Word := foldWords false (frame p) (termValues p)

theorem gridWord_polytime : ComputableInPolyTime gridWord encInput encBits :=
  (foldWords_polytime false).comp (frame_polytime.prod termValues_polytime)

noncomputable section

local notation "Bit" => ZMod 2
variable {k h m n : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic] [Fact ((Modulus M).natDegree = k)]
variable [Algebra Bit (K M)]
variable (nodes : Fin h → K M) (labels : Fin n → Fin m → Fin h)
variable (budget : ℕ) (bits : List Bool) (x : Fin m → K M)
local notation "w" => wire M

def fromActual : Input :=
  (((budget,(k,residueBoolWord M)), List.ofFn (w ∘ nodes),
      List.ofFn (fun i : Fin n => List.ofFn (w ∘ gridPoint nodes (labels i)))),
    bits,List.ofFn (w ∘ x))

private theorem getD_ofFn {A : Type} {d : ℕ} (f : Fin d → A) (i : Fin d) (a : A) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem range_as_ofFn {A : Type} {d : ℕ} (f : ℕ → A) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

def axisScalar (i : Fin n) (j : Fin m) (b : Fin h) : K M :=
  if nodes (labels i j) = nodes b then 1
  else (nodes (labels i j) - nodes b)⁻¹ * (x j - nodes b)

private theorem axisValue_exact (hk : 0 < k)
    (hb : 2^k ≤ nativeLayoutFieldBudget budget) (i : Fin n) (j : Fin m) :
    axisValue ((fromActual M nodes labels budget bits x,i.val),j.val) =
      w (∏ b, axisScalar M nodes labels x i j b) := by
  let p := fromActual M nodes labels budget bits x
  change foldWords true (frame p) (axisFactors (axisRequest ((p,i.val),j.val))) = _
  have hp : axisRequest ((p,i.val),j.val) =
      ((budget,(k,residueBoolWord M)),(w (x j),w (nodes (labels i j))),List.ofFn (w ∘ nodes)) := by
    simp only [axisRequest,p,fromActual,getD_ofFn,Function.comp_apply,gridPoint]
  rw [hp]
  have hv :
      axisFactors ((budget,(k,residueBoolWord M)),(w (x j),w (nodes (labels i j))),List.ofFn (w ∘ nodes)) =
        (List.ofFn (axisScalar M nodes labels x i j)).map w := by
    simp only [axisFactors,List.map_ofFn]
    refine congrArg (fun f : Fin h → Word => List.ofFn f) (funext fun b => ?_)
    exact factorWord_exact M hk budget hb _ _ _
  rw [hv,foldWords_mul_exact M (frame p) rfl rfl hk,List.prod_ofFn]

private theorem basisValue_exact (hn : Function.Injective nodes) (hk : 0 < k)
    (hb : 2^k ≤ nativeLayoutFieldBudget budget) (i : Fin n) :
    basisValue (fromActual M nodes labels budget bits x,i.val) =
      w (MvPolynomial.eval x (gridBasis nodes (labels i))) := by
  let p := fromActual M nodes labels budget bits x
  let a (j : Fin m) := ∏ b, axisScalar M nodes labels x i j b
  have hval : basisValues (p,i.val) = (List.ofFn a).map w := by
    change (List.range (List.ofFn (w ∘ x)).length).map (fun j => axisValue ((p,i.val),j)) = _
    rw [List.length_ofFn,range_as_ofFn,List.map_ofFn]
    exact congrArg (fun f : Fin m → Word => List.ofFn f) (funext fun j => axisValue_exact M nodes labels budget bits x hk hb i j)
  rw [basisValue,hval,foldWords_mul_exact M (frame p) rfl rfl hk,List.prod_ofFn]
  apply congrArg w
  simp only [gridBasis,map_prod,map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X]
  apply Finset.prod_congr rfl
  intro j _
  let f (b : Fin h) := axisScalar M nodes labels x i j b
  symm
  calc
    _ = ∏ b ∈ Finset.univ.erase (labels i j), f b := by
      apply Finset.prod_congr rfl
      intro b hb'
      have hne : nodes (labels i j) ≠ nodes b :=
        fun he => (Finset.mem_erase.mp hb').1 (hn he).symm
      simp only [f,axisScalar,ite_eq_right hne]
    _ = ∏ b, f b := by
      apply Finset.prod_subset (Finset.erase_subset _ _)
      intro b _ hb'
      have he : b = labels i j := by simpa only [Finset.mem_erase,Finset.mem_univ,and_true,not_not] using hb'
      simp [f,axisScalar,he]

/-- Exact value of the actual sparse characteristic-two CVY input
interpolation, even at a query point outside of the source grid. -/
theorem gridWord_exact (hn : Function.Injective nodes) (hk : 0 < k)
    (hb : 2^k ≤ nativeLayoutFieldBudget budget) :
    gridWord (fromActual M nodes labels budget bits x) =
      w (MvPolynomial.eval x (bitGridInterpolation nodes labels (rowVec n bits))) := by
  let p := fromActual M nodes labels budget bits x
  let c (i : Fin n) := algebraMap Bit (K M) (rowVec n bits i) *
    MvPolynomial.eval x (gridBasis nodes (labels i))
  have hval : termValues p = (List.ofFn c).map w := by
    change (List.range (List.ofFn (fun i : Fin n => List.ofFn (w ∘ gridPoint nodes (labels i)))).length).map
      (fun i => termValue (p,i)) = _
    rw [List.length_ofFn,range_as_ofFn,List.map_ofFn]
    refine congrArg (fun f : Fin n → Word => List.ofFn f) (funext fun i => ?_)
    have he := basisValue_exact M nodes labels budget bits x hn hk hb i
    change (if bits.getD i.val false then basisValue (p,i.val) else foldWords false (frame p) []) =
      w ((algebraMap Bit (K M)) (if bits.getD i.val false then 1 else 0) *
        MvPolynomial.eval x (gridBasis nodes (labels i)))
    by_cases ht : bits.getD i.val false = true
    · rw [ite_eq_left ht,ite_eq_left ht,map_one,one_mul]
      exact he
    · rw [ite_eq_right ht,ite_eq_right ht,map_zero,zero_mul]
      simpa only [List.map_nil,List.sum_nil] using foldWords_add_exact M (frame p) rfl []
  rw [gridWord,hval,foldWords_add_exact M (frame p) rfl,List.sum_ofFn]
  apply congrArg w
  have hp : bitGridInterpolation nodes labels (rowVec n bits) =
      ∑ i : Fin n, (algebraMap Bit (K M) (rowVec n bits i)) • gridBasis nodes (labels i) :=
    gridInterpolation_apply nodes labels (fun i => algebraMap Bit (K M) (rowVec n bits i))
  rw [hp,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [c, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

end
end HaltingLCS.NativeCVYHonestGrid

#print axioms HaltingLCS.NativeCVYHonestGrid.gridWord_polytime
#print axioms HaltingLCS.NativeCVYHonestGrid.gridWord_exact
