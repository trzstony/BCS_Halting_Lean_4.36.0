import NativeKernelHonestPartial

/-! The complete family of honest slice evaluations in actualTagIndex
order. The first word is X, and the remaining m+1 words are the partial
sums, with no extra padding positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace HaltingLCS.NativeKernelHonestSlices

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSKernelCode HaltingLCSCodeView
open HaltingLCS.NativeFieldMasks HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeCoefficientRows
open HaltingLCS.NativeBinarySelection (rowVec)
open ProjectionPCPFieldBitNativeCodec
open NativeKernelPaddedInterpolation NativeKernelHonestPartial
open scoped BigOperators

abbrev SliceInput := Input × Row
def encSlices : SliceInput ↪ List Bool := encPair encInput encBits

def sliceHead (p : SliceInput) : Word :=
  NativeKernelHonestX.xWord (xArgs ((p.1,p.2,0),0))

def sliceTerm (q : SliceInput × ℕ) : Word := partialWord (q.1.1,q.1.2,q.2)

def sliceIndices (p : SliceInput) : List ℕ := List.range (dimension p.1 + 1)

def sliceTail (p : SliceInput) : Words := (sliceIndices p).map (fun t => sliceTerm (p,t))

def honestSliceWords (p : SliceInput) : Words := sliceHead p :: sliceTail p

private theorem dimensionInput_polytime : ComputableInPolyTime dimension encInput encUnary := by
  let p : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  exact p.snd'.snd'.snd'.fst'

private theorem toPartial_polytime : ComputableInPolyTime
    (fun p : SliceInput × ℕ => (p.1.1,p.1.2,p.2) : SliceInput × ℕ → PartialInput)
    (encPair encSlices encUnary) encPartial := by
  let f := fst encSlices encUnary
  exact f.fst'.prod (f.snd'.prod (snd encSlices encUnary))

private theorem toZeroTerm_polytime : ComputableInPolyTime
    (fun p : SliceInput => ((p.1,p.2,0),0) : SliceInput → TermInput) encSlices encTerm := by
  exact ((fst encInput encBits).prod ((snd encInput encBits).prod (const 0))).prod (const 0)

private theorem sliceIndices_polytime :
    ComputableInPolyTime sliceIndices encSlices (encList encUnary) := by
  have hd : ComputableInPolyTime (fun p : SliceInput => dimension p.1) encSlices encUnary :=
    dimensionInput_polytime.comp (fst encInput encBits)
  exact range.comp (unary_add' hd (const 1))

private theorem sliceHead_polytime : ComputableInPolyTime sliceHead encSlices encBits :=
  NativeKernelHonestX.xWord_polytime.comp (xArgs_polytime.comp toZeroTerm_polytime)

private theorem sliceTerm_polytime :
    ComputableInPolyTime sliceTerm (encPair encSlices encUnary) encBits :=
  partialWord_polytime.comp toPartial_polytime

private theorem sliceTail_polytime : ComputableInPolyTime sliceTail encSlices encWords :=
  mapWithInput (f := fun p t => sliceTerm (p,t)) sliceIndices_polytime sliceTerm_polytime

theorem honestSliceWords_polytime : ComputableInPolyTime honestSliceWords encSlices encWords :=
  cons' (head := sliceHead) (tail := sliceTail) sliceHead_polytime sliceTail_polytime

theorem honestSliceWords_length (p : SliceInput) :
    (honestSliceWords p).length = 1 + (dimension p.1 + 1) := by
  simp [honestSliceWords,sliceTail,sliceIndices,Nat.add_comm]

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (mat : List Row) (bits : Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => K S.modulus
local notation "D" => actual S mat

local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

/-- Exact emitted field word at each logical honest tag, including
arbitrary off-grid evaluation points. -/
theorem honestSliceWords_exact (hn : 0 < n) (x y : Fin m₀ → Q) (τ : HonestTag m₀) :
    (honestSliceWords (fromActual S mat (Fin.addCases x y),bits)).getD ((actualTagIndex m₀) τ).val [] =
      wire S.modulus (MvPolynomial.eval (Fin.addCases x y)
        (honestSliceLinear (D).grid (D).row (D).col (D).matrix (rowVec n bits) τ)) := by
  cases τ with
  | inl u =>
    cases u
    change NativeKernelHonestX.xWord (xArgs ((fromActual S mat (Fin.addCases x y),bits,0),0)) = _
    rw [x_args_zero_exact,NativeKernelHonestX.honestX_exact S bits hn]
    change wire S.modulus (MvPolynomial.eval y (paddedInputPoly (D).grid (D).col (rowVec n bits))) =
      wire S.modulus (MvPolynomial.eval (Fin.addCases x y)
        (MvPolynomial.rename (gridRight m₀) (paddedInputPoly (D).grid (D).col (rowVec n bits))))
    rw [eval_gridRight]
  | inr t =>
    have hi : ((actualTagIndex m₀) (.inr t)).val = t.val + 1 := by
      change 1 + t.val = _
      omega
    rw [hi,honestSliceWords]
    change ((List.range (m₀ + 1)).map (fun t =>
      partialWord (fromActual S mat (Fin.addCases x y),bits,t))).getD t.val [] = _
    rw [List.getD_eq_getElem _ _ (by simpa using t.isLt),List.getElem_map,List.getElem_range,
      partialWord_exact S mat bits hn (by omega : t.val ≤ m₀) x y]
    rfl

theorem honestSliceWords_complete (hn : 0 < n) (x y : Fin m₀ → Q) :
    honestSliceWords (fromActual S mat (Fin.addCases x y),bits) =
      List.ofFn (fun i : Fin (1 + (m₀ + 1)) => wire S.modulus
        (MvPolynomial.eval (Fin.addCases x y)
          (honestSliceLinear (D).grid (D).row (D).col (D).matrix (rowVec n bits)
            ((actualTagIndex m₀).symm i)))) := by
  apply List.ext_getElem (by simp only [honestSliceWords_length,List.length_ofFn]; rfl)
  intro i hi hj
  rw [List.getElem_ofFn]
  have hij : i < 1 + (m₀ + 1) := by
    simpa only [List.length_ofFn] using hj
  let j : Fin (1 + (m₀ + 1)) := ⟨i,hij⟩
  have he := honestSliceWords_exact S mat bits hn x y ((actualTagIndex m₀).symm j)
  rw [(actualTagIndex m₀).apply_symm_apply] at he
  simpa only [j,List.getD_eq_getElem _ _ hi] using he

end
end HaltingLCS.NativeKernelHonestSlices

#print axioms HaltingLCS.NativeKernelHonestSlices.honestSliceWords_polytime
#print axioms HaltingLCS.NativeKernelHonestSlices.honestSliceWords_exact
#print axioms HaltingLCS.NativeKernelHonestSlices.honestSliceWords_complete
