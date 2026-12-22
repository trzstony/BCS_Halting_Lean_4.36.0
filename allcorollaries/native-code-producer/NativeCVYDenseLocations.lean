import NativeCVYGeometryExact
import Papers.LowTotalDegree.BCSHalting.CVYBitInterpolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-! Dense CVY input names use the actual radix grid, with digits interpreted
as the first residue labels in the CVY field. This emits all input locations
from the dense width alone, in precisely the source index order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeCVYDenseLocations

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode

abbrev RadixInput := (ℕ × ℕ × ℕ) × ℕ
def encRadix : RadixInput ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary)) encNat

abbrev DigitInput := RadixInput × ℕ
def encDigit : DigitInput ↪ List Bool := encPair encRadix encUnary

def radixDigit (p : DigitInput) : ℕ :=
  p.1.2 / (p.1.1.2.1 ^ p.2) % p.1.1.2.1

theorem radixDigit_polytime : ComputableInPolyTime radixDigit encDigit encNat := by
  have p := fst encRadix encUnary
  have j := snd encRadix encUnary
  have B := unary_to_binary.comp p.fst'.snd'.fst'
  exact binary_mod.comp ((binary_div.comp (p.snd'.prod (binary_pow' B j))).prod B)

def digitWord (p : DigitInput) : List Bool :=
  Cslib.BitString.lowBits p.1.1.1 (radixDigit p)

theorem digitWord_polytime : ComputableInPolyTime digitWord encDigit encBits :=
  bitsLow (fst encRadix encUnary).fst'.fst' radixDigit_polytime

def radixPoint (p : RadixInput) : PointWords :=
  (List.range p.1.2.2).map (fun j => digitWord (p,j))

theorem radixPoint_polytime : ComputableInPolyTime radixPoint encRadix pointWordsEncoding := by
  have p := fst (encPair encUnary (encPair encUnary encUnary)) encNat
  exact mapWithInput (unary_range' p.snd'.snd') digitWord_polytime

theorem radixPoint_exact (e h d : ℕ) (i : Fin (h^d)) :
    radixPoint ((e,h,d),i.val) = List.ofFn (fun j : Fin d =>
      Cslib.BitString.lowBits e ((finFunctionFinEquiv.symm i j : Fin h)).val) := by
  apply List.ext_getElem (by simp [radixPoint])
  intro j hj hj'
  simp only [radixPoint, List.getElem_map, List.getElem_range, List.getElem_ofFn, digitWord, radixDigit]
  rfl

theorem side_polytime : ComputableInPolyTime bitGridSide encUnary encUnary :=
  (unary_clog_const 2).comp (unary_max.comp ((const 16).prod id'))

def nativeLocation (p : ℕ × ℕ) : PointWords :=
  radixPoint ((manuscriptFieldBits p.1,bitGridSide p.1,manuscriptDim (p.1,false)),p.2)

theorem nativeLocation_polytime :
    ComputableInPolyTime nativeLocation (encPair encUnary encNat) pointWordsEncoding := by
  have n := fst encUnary encNat
  have i := snd encUnary encNat
  have k := manuscriptFieldBits_polytime.comp n
  have h := side_polytime.comp n
  have d := manuscriptDim_polytime.comp (n.prod (const false))
  exact radixPoint_polytime.comp ((k.prod (h.prod d)).prod i)

def nativeLocations (n : ℕ) : List PointWords :=
  (List.range n).map fun i => nativeLocation (n,i)

theorem nativeLocations_polytime : ComputableInPolyTime nativeLocations encUnary (encList pointWordsEncoding) :=
  mapWithInput range (nativeLocation_polytime.comp
    ((fst encUnary encUnary).prod (unary_to_binary.comp (snd encUnary encUnary))))

noncomputable section

attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {n : ℕ} (M : Vector Bit (manuscriptFieldBits n+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic]
variable [Fact ((Modulus M).natDegree = manuscriptFieldBits n)]

theorem grid_room : bitGridSide n ≤ Fintype.card (K M) := by
  rw [nativeField_card]
  exact (le_max_left ..).trans (Nat.le_pow_clog (by decide) _)

def concreteLocations : Fin n → Point (K M) (bitOuterDim n) :=
  gridPoint (firstLabels M (grid_room M)) ∘ concreteGridLabels n

theorem concreteLocations_injective : Function.Injective (concreteLocations M) :=
  (gridPoint_injective (firstLabels M (grid_room M)).injective).comp (concreteGridLabels n).injective

theorem nativeLocation_exact (i : Fin n) :
    nativeLocation (n,i.val) = List.ofFn (wire M ∘ concreteLocations M i) := by
  unfold nativeLocation
  change radixPoint ((manuscriptFieldBits n,bitGridSide n,bitOuterDim n),i.val) = _
  rw [show i.val = (Fin.castLE (bitGridCapacity n) i).val from rfl, radixPoint_exact]
  apply congrArg List.ofFn
  funext j
  exact (firstLabels_wire M (grid_room M) (concreteGridLabels n i j)).symm

theorem nativeLocations_exact :
    nativeLocations n = List.ofFn (fun i : Fin n => List.ofFn (wire M ∘ concreteLocations M i)) := by
  apply List.ext_getElem (by simp [nativeLocations])
  intro i h₁ h₂
  simp only [nativeLocations, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact nativeLocation_exact M ⟨i,by simpa [nativeLocations] using h₁⟩

end

end HaltingLCS.NativeCVYDenseLocations

#print axioms HaltingLCS.NativeCVYDenseLocations.nativeLocations_polytime
#print axioms HaltingLCS.NativeCVYDenseLocations.nativeLocations_exact
#print axioms HaltingLCS.NativeCVYDenseLocations.concreteLocations_injective
