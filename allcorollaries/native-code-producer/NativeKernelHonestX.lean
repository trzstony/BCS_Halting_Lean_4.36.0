import NativeKernelPaddedInterpolation

set_option autoImplicit false
set_option maxHeartbeats 550000

/-! The honest input polynomial is one grid row of exactly the same
padded interpolation already implemented for the check matrix. A
one-row matrix and the first grid point realize it without a second
native interpolation program. -/
namespace HaltingLCS.NativeKernelHonestX

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open HaltingLCSKernelSampler HaltingLCSCodeView
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeConcreteKernelSetup
open HaltingLCS.NativeFieldMasks
open CVY ProjectionPCPGrid
open HaltingLCS.NativeCoefficientRows HaltingLCS.NativeBinarySelection
open ProjectionPCPFieldBitNativeCodec Tuple
open scoped BigOperators

abbrev Input := NativeKernelPaddedInterpolation.FieldParams × (ℕ × (ℕ × (ℕ × (Row × List Row))))
def encInput : Input ↪ List Bool :=
  encPair NativeKernelPaddedInterpolation.encFieldParams
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encBits eRows))))

def asMatrix (p : Input) : NativeKernelPaddedInterpolation.Input :=
  let ⟨f,n,h,m,x,y⟩ := p
  (f,n,h,m,[x],List.replicate m (List.replicate f.1 false) ++ y)

theorem asMatrix_polytime : ComputableInPolyTime asMatrix encInput NativeKernelPaddedInterpolation.encInput := by
  have h : ComputableInPolyTime (id : Input → Input) encInput encInput := id'
  have zero := (bitsReplicate false).comp h.fst'.fst'
  have hz := ComputableInPolyTime.replicate h.snd'.snd'.snd'.fst' zero
  have hx := h.snd'.snd'.snd'.snd'.fst'.cons' (const [])
  have hy := listAppend' hz h.snd'.snd'.snd'.snd'.snd'
  exact h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.fst'.prod (hx.prod hy))))

def xWord (p : Input) : Row := NativeKernelPaddedInterpolation.coefficientWord (asMatrix p)

theorem xWord_polytime : ComputableInPolyTime xWord encInput encBits :=
  NativeKernelPaddedInterpolation.coefficientWord_polytime.comp asMatrix_polytime

section Formula

open MvPolynomial

variable {F I J : Type} [Field F] [Algebra Bit F] [Fintype I] [Fintype J] {h m : ℕ}

theorem eval_honestCoef_row (e : Fin h → F) (he : Function.Injective e)
    (row : I ↪ Grid h m) (col : J ↪ Grid h m) (A : I → J → Bit)
    (i : I) (y : Fin m → F) :
    eval (Fin.addCases (e ∘ row i) y) (honestCoef e row col A) =
      eval y (paddedInputPoly e col (A i)) := by
  classical
  simp only [honestCoef,matrixInterpolate,map_sum,map_mul,eval_gridLeft,eval_gridRight,
    eval_interpolate e he,paddedMatrix_row]
  change _ = eval y (interpolate e (paddedInput col (A i)))
  simp only [interpolate,map_sum,map_mul,MvPolynomial.eval_C]

end Formula

noncomputable section
attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (S : Selected n) (bits : Row)
local notation "k₀" => fieldWidth (kernelTarget n)
local notation "h₀" => Chosen.gridSide n
local notation "m₀" => Chosen.gridDimension n
local notation "Q" => NativeConcreteKernel.K S.modulus
local instance : Fact (Irreducible (Modulus S.modulus)) := ⟨S.irreducible⟩
local instance : Fact (Modulus S.modulus).Monic := ⟨S.monic⟩
local instance : Fact ((Modulus S.modulus).natDegree = k₀) := ⟨S.degree⟩

def inputForX (y : Fin m₀ → Q) : Input :=
  ((k₀,residueBoolWord S.modulus),n,h₀,m₀,bits,List.ofFn (fun i => wire S.modulus (y i)))

/-- Honest input polynomial evaluation, off-grid as well as on-grid,
over the exact field emitted for this input size. -/
theorem honestX_exact (hn : 0 < n) (y : Fin m₀ → Q) :
    xWord (inputForX S bits y) =
      wire S.modulus (MvPolynomial.eval y
        (paddedInputPoly (actual S [bits]).grid (actual S [bits]).col (rowVec n bits))) := by
  let D := actual S [bits]
  let i : Fin n := ⟨0,hn⟩
  let z : Fin (m₀ + m₀) → Q := Fin.addCases (D.grid ∘ D.row i) y
  have h0 (j : Fin m₀) : (D.row i j).val = 0 := by
    change NativeKernelPaddedInterpolation.radixDigit h₀ 0 j.val = 0
    simp [NativeKernelPaddedInterpolation.radixDigit]
  have hw (j : Fin m₀) : wire S.modulus (D.grid (D.row i j)) = List.replicate k₀ false := by
    have hg : h₀ ≤ Fintype.card Q := by
      simpa using Fintype.card_le_of_injective D.grid D.grid.injective
    change wire S.modulus (firstLabels S.modulus hg (D.row i j)) = _
    rw [firstLabels_wire,h0]
    simp [Cslib.BitString.lowBits, show Nat.testBit 0 = (fun _ => false) from funext (by simp), List.map_const']
  have hl :
      List.ofFn (fun a => wire S.modulus (z a)) =
        List.replicate m₀ (List.replicate k₀ false) ++ List.ofFn (fun j => wire S.modulus (y j)) := by
    rw [List.ofFn_add]
    simp only [z,Fin.addCases_right]
    congr 1
    rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext j
    change wire S.modulus (Fin.addCases (D.grid ∘ D.row i) y (j.castAdd m₀)) = _
    rw [Fin.addCases_left]
    exact hw j
  have hs : asMatrix (inputForX S bits y) = NativeKernelPaddedInterpolation.fromActual S [bits] z := by
    simp only [asMatrix,inputForX,NativeKernelPaddedInterpolation.fromActual,hl]
  have hrow : D.matrix i = rowVec n bits := rfl
  unfold xWord
  rw [hs,NativeKernelPaddedInterpolation.coefficientWord_exact]
  change wire S.modulus (MvPolynomial.eval (Fin.addCases (D.grid ∘ D.row i) y) D.coeff) = _
  rw [ConcreteData.coeff, eval_honestCoef_row _ D.grid.injective, hrow]

end
end HaltingLCS.NativeKernelHonestX

#print axioms HaltingLCS.NativeKernelHonestX.xWord_polytime
#print axioms HaltingLCS.NativeKernelHonestX.honestX_exact
