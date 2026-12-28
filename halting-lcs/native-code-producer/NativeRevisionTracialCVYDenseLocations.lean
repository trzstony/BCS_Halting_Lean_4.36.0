import NativeCVYDenseLocations
import NativeRevisionTracialFieldSetup
import Papers.LowTotalDegree.BCSHalting.CVYBitInterpolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-! Dense CVY input names use the actual radix grid, with digits interpreted
as the first residue labels in the CVY field. This emits all input locations
from the dense width alone, in precisely the source index order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

namespace HaltingLCS.NativeRevisionTracialCVYDenseLocations

open Turing.MultiTapeTM ComputableInPolyTime
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting
open CVY
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeCVYLines
open ProjectionPCPFieldBitNativeCodec ProjectionPCPFieldBitNativePointCode

open NativeCVYDenseLocations
def nativeLocation (p : ℕ × ℕ) : PointWords :=
  radixPoint ((NativeRevisionTracialFieldSetup.Bit.width p.1,bitGridSide p.1,manuscriptDim (p.1,false)),p.2)

theorem nativeLocation_polytime :
    ComputableInPolyTime nativeLocation (encPair encUnary encNat) pointWordsEncoding := by
  have n := fst encUnary encNat
  have i := snd encUnary encNat
  have k := NativeRevisionTracialFieldSetup.Bit.width_polytime.comp n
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

variable {n : ℕ} (M : Vector Bit (NativeRevisionTracialFieldSetup.Bit.width n+1))
variable [Fact (Irreducible (Modulus M))] [Fact (Modulus M).Monic]
variable [Fact ((Modulus M).natDegree = NativeRevisionTracialFieldSetup.Bit.width n)]

theorem grid_room : bitGridSide n ≤ Fintype.card (K M) := by
  rw [nativeField_card]
  exact NativeRevisionTracialFieldSetup.Bit.grid_room n

def concreteLocations : Fin n → Point (K M) (bitOuterDim n) :=
  gridPoint (firstLabels M (grid_room M)) ∘ concreteGridLabels n

theorem concreteLocations_injective : Function.Injective (concreteLocations M) :=
  (gridPoint_injective (firstLabels M (grid_room M)).injective).comp (concreteGridLabels n).injective

theorem nativeLocation_exact (i : Fin n) :
    nativeLocation (n,i.val) = List.ofFn (wire M ∘ concreteLocations M i) := by
  unfold nativeLocation
  change radixPoint ((NativeRevisionTracialFieldSetup.Bit.width n,bitGridSide n,bitOuterDim n),i.val) = _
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

end HaltingLCS.NativeRevisionTracialCVYDenseLocations


#print axioms HaltingLCS.NativeRevisionTracialCVYDenseLocations.nativeLocations_exact
