import NativeKernelOrdinarySlots
import NativeKernelLineTable

/-! The arithmetic ordinary slot producer follows exactly the
first/second-point parameterization and the native residue-word order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
namespace HaltingLCS.NativeKernelOrdinarySlotsExact

open Turing.MultiTapeTM
open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Tuple
open ProjectionPCPFieldBitNativeAffine ProjectionPCPFieldBitNativeCodec
open ProjectionPCPFieldBitNativePointCode
open ProjectionPCPFieldBitNativeFieldLabel
open HaltingLCS.NativeConcreteKernel HaltingLCS.NativeKernelBitNames
open HaltingLCS.NativeKernelOrdinarySlots HaltingLCS.NativeCVYLines
open HaltingLCS.NativeKernelLineTable (fieldOrderList fieldOrderList_wire)

noncomputable section
attribute [local instance] HaltingLCS.NativeConcreteKernel.nativeFintype
  HaltingLCS.NativeConcreteKernel.nativeDecEq

variable {k d : ℕ} (M : Vector Bit (k+1))
variable [Fact (Irreducible (Modulus M))] [Fact ((Modulus M).Monic)]
  [Fact ((Modulus M).natDegree = k)]

local notation "ef" => label M
local notation "Line" => LocalVerifierSampler.Line
local notation "pm" => pointWord M
local notation "enc" => residueEncode M Fact.out Fact.out

theorem affine_word (a b : Fin d → K M) (t : K M) (hL : M.get (Fin.last k) = 1) :
    affineParameter ((residueBoolWord M,pm a,pm b),wire M t) = pm (a+t • b) := by
  change affineParameter ((residueBoolWord M,List.ofFn fun i => residueBoolWord (enc (a i)),
    List.ofFn fun i => residueBoolWord (enc (b i))),residueBoolWord (enc t)) = _
  rw [affineParameter_exact]
  apply congrArg List.ofFn
  funext i
  change residueBoolWord (residueAffine M (enc t) (enc (a i)) (enc (b i))) =
    residueBoolWord (enc ((a+t • b) i))
  apply congrArg residueBoolWord
  apply (Function.LeftInverse.injective (residueEncode_decode M Fact.out Fact.out))
  have hm : (Modulus M).Monic := Fact.out
  have he : (Modulus M).degree = (k : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, (Fact.out : (Modulus M).natDegree = k)]
  rw [residueAffine_decode M _ _ _ hL hm he]
  simp only [residueDecode_encode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

def nativeInput (n : ℕ) (l : Line (K M) d) : Input :=
  (((n,k),d),residueBoolWord M,Cslib.BitString.enumList k,
    canonicalPair M Fact.out Fact.out l)

theorem points_exact (n : ℕ) (l : Line (K M) d) (hL : M.get (Fin.last k) = 1) :
    pointsAt (nativeInput M n l) =
      (fieldOrderList M).map (pm ∘ CanonicalVerifierLines.point ef l) := by
  let a := CanonicalVerifierLines.base ef l
  let b := (CanonicalVerifierLines.pointLabel ef).symm (CanonicalVerifierLines.second ef l)
  have hA : nativePointCode (pm a) = (canonicalPair M Fact.out Fact.out l).1 := by
    rw [point_code]
    simp [a, CanonicalVerifierLines.base,canonicalPair,label]
  have hB : nativePointCode (pm b) = (canonicalPair M Fact.out Fact.out l).2 := by
    rw [point_code]
    simp [b,canonicalPair,label]
  change affineParameters ((residueBoolWord M,
    uncode ((k,d),(canonicalPair M Fact.out Fact.out l).1),
    pairDifference (uncode ((k,d),(canonicalPair M Fact.out Fact.out l).2),
      uncode ((k,d),(canonicalPair M Fact.out Fact.out l).1))), Cslib.BitString.enumList k) = _
  rw [← hA, ← hB, uncode_exact, uncode_exact, ← fieldOrderList_wire M]
  have hd : pairDifference (pm b,pm a) = pm (b-a) :=
    pointDifference_exact M Fact.out Fact.out b a
  rw [hd]
  simp only [affineParameters, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact affine_word M a (b-a) t hL

theorem names_exact (n : ℕ) (l : Line (K M) d) (hL : M.get (Fin.last k) = 1) :
    slots (nativeInput M n l) =
      (fieldOrderList M).flatMap fun t =>
        (fieldOrderList M).map fun b =>
          (HaltingLCS.NativeConcreteViewLabels.nameEquiv M n d
            (.inr (CanonicalVerifierLines.point ef l t,b))).val := by
  unfold slots
  rw [points_exact M n l hL]
  change ((fieldOrderList M).map _).flatMap _ = _
  rw [List.flatMap_map]
  change (List.map _ (fieldOrderList M)).flatten = (List.map _ (fieldOrderList M)).flatten
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t _
  unfold NativeKernelBitSlots.atPoint
  change (Cslib.BitString.enumList k).map _ = _
  rw [← fieldOrderList_wire M, List.map_map]
  apply List.map_congr_left
  intro b _
  exact proof_exact M n _ b

end
end HaltingLCS.NativeKernelOrdinarySlotsExact

#print axioms HaltingLCS.NativeKernelOrdinarySlotsExact.points_exact
#print axioms HaltingLCS.NativeKernelOrdinarySlotsExact.names_exact
