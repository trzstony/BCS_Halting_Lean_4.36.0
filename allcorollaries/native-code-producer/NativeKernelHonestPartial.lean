import NativeKernelHonestPrefix
import NativeKernelHonestX

/-! Native evaluation of each actual honest partial polynomial. The
fold ranges over exactly the H^t prefix substitutions, evaluates the
existing padded Ã and X at each substituted point, and adds their
products in the emitted field. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestPartial

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSKernelCode HaltingLCSCodeView
open Tuple ProjectionPCPFieldBitNativeCodec
open HaltingLCS.NativeBinaryNullspace HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection (rowVec)
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open NativeKernelPaddedInterpolation NativeKernelHonestPrefix
open scoped BigOperators

abbrev PartialInput := Input × (Row × ℕ)
def encPartial : PartialInput ↪ List Bool := encPair encInput (encPair encBits encUnary)

abbrev TermInput := PartialInput × ℕ
def encTerm : TermInput ↪ List Bool := encPair encPartial encUnary

def prefixArgs (q : TermInput) : PrefixInput := (q.1.1,q.1.2.2,q.2)

theorem prefixArgs_polytime : ComputableInPolyTime prefixArgs encTerm encPrefix := by
  unfold prefixArgs encTerm encPartial encPrefix
  fun_prop

def xArgs (q : TermInput) : NativeKernelHonestX.Input :=
  let p := q.1.1
  (p.1,size p,side p,dimension p,q.1.2.1,prefixRightWords (prefixArgs q))

theorem xArgs_polytime :
    ComputableInPolyTime xArgs encTerm NativeKernelHonestX.encInput := by
  let r := fst encPartial encUnary
  let p := r.fst'
  have hy := prefixRightWords_polytime.comp prefixArgs_polytime
  unfold NativeKernelHonestX.encInput
  exact p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod
    (p.snd'.snd'.snd'.fst'.prod (r.snd'.fst'.prod hy))))

def prefixTerm (q : TermInput) : Word :=
  nativeBinaryFieldMul (modulusWord q.1.1,coefficientWord (atPrefix (prefixArgs q)),
    NativeKernelHonestX.xWord (xArgs q))

theorem prefixTerm_polytime : ComputableInPolyTime prefixTerm encTerm encBits := by
  let p := (fst encPartial encUnary).fst'
  exact nativeBinaryFieldMul_polytime.comp (p.fst'.snd'.prod
    ((coefficientWord_polytime.comp (atPrefix_polytime.comp prefixArgs_polytime)).prod
      (NativeKernelHonestX.xWord_polytime.comp xArgs_polytime)))

def partialWord (p : PartialInput) : Word :=
  foldWords false p.1 ((prefixIndices (size p.1,p.2.2)).map (fun i => prefixTerm (p,i)))

theorem partialWord_polytime : ComputableInPolyTime partialWord encPartial encBits := by
  let p := fst encInput (encPair encBits encUnary)
  have hidx := prefixIndices_polytime.comp (p.snd'.fst'.prod
    (snd encInput (encPair encBits encUnary)).snd')
  exact (foldWords_polytime false).comp (p.prod
    (mapWithInput (f := fun p i => prefixTerm (p,i)) hidx prefixTerm_polytime))

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D" => actual S mat
local notation "wire₀" => wire S.modulus

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

private def pxy (x y : Fin m₀ → Q) : Input :=
  fromActual S mat (Fin.addCases x y)

variable {t : ℕ}

private def substituted (y : Fin m₀ → Q) (i : Fin (h₀ ^ t)) : Fin m₀ → Q :=
  prefixPoint y ((D).grid ∘ finFunctionFinEquiv.symm i)

private theorem pxy_point_left (x y : Fin m₀ → Q) (j : Fin m₀) :
    (point (pxy S mat x y)).getD j.val [] = wire₀ (x j) := by
  change (List.ofFn _).getD j.val [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt.trans_le (Nat.le_add_right m₀ m₀)),
    List.getElem_ofFn]
  exact congrArg wire₀ (Fin.addCases_left j)

private theorem pxy_point_right (x y : Fin m₀ → Q) (j : Fin m₀) :
    (point (pxy S mat x y)).getD (m₀+j.val) [] = wire₀ (y j) := by
  change (List.ofFn _).getD (m₀+j.val) [] = _
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  exact congrArg wire₀ (Fin.addCases_right j)

private theorem grid_wire (a : Fin h₀) :
    Cslib.BitString.lowBits k₀ a.val = wire₀ ((D).grid a) := by
  have hs : h₀ ≤ Fintype.card Q := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective ((D).grid : Fin h₀ → Q) (D).grid.injective
  have hg : (D).grid = firstLabels S.modulus hs := rfl
  rw [hg]
  exact (firstLabels_wire S.modulus hs a).symm

private theorem left_words_exact (x y : Fin m₀ → Q) :
    leftWords (pxy S mat x y) = List.ofFn (fun j => wire₀ (x j)) := by
  have h (j : Fin m₀) := pxy_point_left S mat x y j
  apply List.ext_getElem (by simp [leftWords,pxy,fromActual,dimension])
  intro j hj h₂
  have hj' : j < m₀ := by simpa [leftWords,pxy,fromActual,dimension] using hj
  simpa only [leftWords,List.getElem_map,List.getElem_range,List.getElem_ofFn] using h ⟨j,hj'⟩

private theorem right_at_exact (x y : Fin m₀ → Q) (idx : Fin (h₀ ^ t)) (j : Fin m₀) :
    prefixRightAt ((pxy S mat x y,t,idx.val),j.val) =
      wire₀ (substituted S mat y idx j) := by
  by_cases hj : j.val < t
  · rw [prefixRightAt,ite_eq_left hj,substituted,prefixPoint,dite_eq_left hj]
    change Cslib.BitString.lowBits k₀ (radixDigit h₀ idx.val j.val) =
      wire₀ ((D).grid (finFunctionFinEquiv.symm idx ⟨j.val,hj⟩))
    exact grid_wire S mat (finFunctionFinEquiv.symm idx ⟨j.val,hj⟩)
  · rw [prefixRightAt,ite_eq_right hj,substituted,prefixPoint,dite_eq_right hj]
    exact pxy_point_right S mat x y j

private theorem right_words_exact (x y : Fin m₀ → Q) (idx : Fin (h₀ ^ t)) :
    prefixRightWords (pxy S mat x y,t,idx.val) =
      List.ofFn (fun j => wire₀ (substituted S mat y idx j)) := by
  have h (j : Fin m₀) := right_at_exact S mat x y idx j
  apply List.ext_getElem (by simp [prefixRightWords,pxy,fromActual,dimension])
  intro j hj h₂
  have hj' : j < m₀ := by simpa [prefixRightWords,pxy,fromActual,dimension] using hj
  simpa only [prefixRightWords,List.getElem_map,List.getElem_range,List.getElem_ofFn] using h ⟨j,hj'⟩

private theorem at_prefix_exact (x y : Fin m₀ → Q) (idx : Fin (h₀ ^ t)) :
    atPrefix (pxy S mat x y,t,idx.val) =
      fromActual S mat (Fin.addCases x (substituted S mat y idx)) := by
  change ((k₀,residueBoolWord S.modulus),n,h₀,m₀,mat,
    leftWords (pxy S mat x y) ++ prefixRightWords (pxy S mat x y,t,idx.val)) = _
  rw [left_words_exact,right_words_exact]
  let y' := substituted S mat y idx
  have hL (j : Fin m₀) :
      wire₀ (Fin.addCases x y' (Fin.castLE (Nat.le_add_right m₀ m₀) j)) = wire₀ (x j) := by
    have he : Fin.castLE (Nat.le_add_right m₀ m₀) j = j.castAdd m₀ := Fin.ext rfl
    rw [he,Fin.addCases_left]
  have hFull : List.ofFn (fun j : Fin (m₀+m₀) => wire₀ (Fin.addCases x y' j)) =
      List.ofFn (fun j => wire₀ (x j)) ++ List.ofFn (fun j => wire₀ (y' j)) := by
    rw [List.ofFn_add]
    simp only [Fin.addCases_right]
    exact congrArg (fun w : Words => w ++ List.ofFn (fun j => wire₀ (y' j)))
      (congrArg (fun f : Fin m₀ → Word => List.ofFn f) (funext hL))
  exact congrArg (fun ws : Words => (((k₀,residueBoolWord S.modulus),n,h₀,m₀,mat,ws) : Input))
    hFull.symm

private theorem x_args_exact (x y : Fin m₀ → Q) (idx : Fin (h₀ ^ t)) :
    xArgs ((pxy S mat x y,bits,t),idx.val) =
      NativeKernelHonestX.inputForX S bits (substituted S mat y idx) := by
  change ((k₀,residueBoolWord S.modulus),n,h₀,m₀,bits,prefixRightWords (pxy S mat x y,t,idx.val)) = _
  rw [right_words_exact]
  rfl

/-- The X request uses the unmodified right point at prefix depth zero. -/
theorem x_args_zero_exact (x y : Fin m₀ → Q) :
    xArgs ((fromActual S mat (Fin.addCases x y),bits,0),0) =
      NativeKernelHonestX.inputForX S bits y := by
  let i : Fin (h₀ ^ 0) := ⟨0,by simp⟩
  have he := x_args_exact S mat bits x y i
  have hy : substituted S mat y i = y := by
    funext j
    simp [substituted,prefixPoint]
  rw [hy] at he
  exact he

private def initialEval (x y : Fin m₀ → Q) : Q :=
  MvPolynomial.eval (Fin.addCases x y) (initialPoly (D).grid (D).row (D).col (D).matrix (rowVec n bits))

private theorem prefix_term_exact (hn : 0 < n) (x y : Fin m₀ → Q) (idx : Fin (h₀ ^ t)) :
    prefixTerm ((pxy S mat x y,bits,t),idx.val) =
      wire₀ (initialEval S mat bits x (substituted S mat y idx)) := by
  let y' := substituted S mat y idx
  change nativeBinaryFieldMul (residueBoolWord S.modulus,
    coefficientWord (atPrefix (pxy S mat x y,t,idx.val)),
    NativeKernelHonestX.xWord (xArgs ((pxy S mat x y,bits,t),idx.val))) = _
  rw [at_prefix_exact,x_args_exact,coefficientWord_exact,NativeKernelHonestX.honestX_exact S bits hn,wire_mul]
  congr 1
  unfold initialEval
  change MvPolynomial.eval (Fin.addCases x y') (D).coeff *
    MvPolynomial.eval y' (paddedInputPoly (actual S [bits]).grid (actual S [bits]).col (rowVec n bits)) =
      MvPolynomial.eval (Fin.addCases x y')
        ((D).coeff * MvPolynomial.rename (gridRight m₀) (paddedInputPoly (D).grid (D).col (rowVec n bits)))
  rw [map_mul,eval_gridRight]
  rfl

private theorem range_as_ofFn {E : Type} {d : ℕ} (f : ℕ → E) :
    (List.range d).map f = List.ofFn (fun i : Fin d => f i.val) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

/-- The actual P_t, at every field point, in the emitted residue basis. -/
theorem partialWord_exact (hn : 0 < n) (ht : t ≤ m₀) (x y : Fin m₀ → Q) :
    partialWord (fromActual S mat (Fin.addCases x y),bits,t) =
      wire₀ (MvPolynomial.eval (Fin.addCases x y)
        (partialLinear (D).grid t
          (initialPoly (D).grid (D).row (D).col (D).matrix (rowVec n bits)))) := by
  let p := pxy S mat x y
  let a (i : Fin (h₀ ^ t)) := initialEval S mat bits x (substituted S mat y i)
  have hi : prefixIndices (size p,t) = List.range (h₀^t) := prefixIndices_exact n t ht
  have hv (i : Fin (h₀ ^ t)) : prefixTerm ((p,bits,t),i.val) = wire₀ (a i) :=
    prefix_term_exact S mat bits hn x y i
  have hl : (prefixIndices (size p,t)).map (fun i => prefixTerm ((p,bits,t),i)) =
      (List.ofFn a).map wire₀ := by
    rw [hi,range_as_ofFn,List.map_ofFn]
    exact congrArg List.ofFn (funext hv)
  change foldWords false p ((prefixIndices (size p,t)).map (fun i => prefixTerm ((p,bits,t),i))) = _
  rw [hl,foldWords_add_exact S.modulus p rfl,List.sum_ofFn,eval_partialLinear _ _ _ _ ht,
    sumCoords_prefix_radix ht]
  rfl

end

end HaltingLCS.NativeKernelHonestPartial

#print axioms HaltingLCS.NativeKernelHonestPartial.partialWord_polytime
#print axioms HaltingLCS.NativeKernelHonestPartial.partialWord_exact
