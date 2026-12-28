import NativeQuadraticAnalyticFiniteTransfer
import NativeQuadraticAnalyticSelectedSpec
import NativeQuadraticAnalyticSelectedActualCoefficientGates
import NativeQuadraticAnalyticSelectedActualCornerIdentities
import ActualDiagonalGroup
import Section8FiniteTransfer

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace HaltingLCS.QuadraticSelected
open HaltingLCS.ActualCornerErrors
open HaltingLCS.LiteralTests
open Filter Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DetectingSupport hiding BinaryAlgebra
open HaltingLCS.LiteralTests HaltingLCS.SpectralRoots
open HaltingLCSRootWords
open HaltingLCSExtendSplits HaltingLCSExtendGerm HaltingLCSExtendInput HaltingLCSExtendWords.Base
open HaltingLCSExtendCornerGerm HaltingLCSExtendTraceGerm
open HaltingLCS.SpectralRoots.Section8FiniteTransferTiling
open HaltingLCS.SpectralRoots.Section8FiniteTransfer

noncomputable section
variable (T : ℕ → Spec) (r : ℕ) (hr : 4 < r)
variable (Ω : Ultrafilter ℕ) (dim : ℕ → ℕ)
variable (R : CornerRoots (Ω : Filter ℕ) dim (fun n => V1 (T n)) (fun n => V2 (T n))
  (manuscriptGeometry r hr))
variable (hI : ∀ i a, R.includeD i a = firstInclude (T i) a)
variable (hU : ∀ i, R.unit i = firstUnit (T i))
variable (hB : ∀ i a b, R.beta i a b = coefficientProduct 2 2 a b)
variable {S : Type} (coords : Coordinates S ≃ₗ[ZMod 2] CoeffGerm (Ω : Filter ℕ) (fun n => V1 (T n)))
variable (hunit : coords (basisDigit none) = cls (Ω : Filter ℕ) (fun n => V1 (T n)) R.unit)

def relLabel (T : ℕ → Spec)
    (W : ∀ n, Submodule (ZMod 2) (Free (T n).A))
    (p : ∀ n, Option {x // x ∈ (T n).rels}) (n : ℕ) : W n :=
  NativeQuadraticAnalytic.relLabel' (fun n => (T n).A) (fun n => (T n).rels) W p n

def markedLabel (T : ℕ → Spec)
    (W : ∀ n, Submodule (ZMod 2) (Free (T n).A))
    (mark : ∀ n, Mark (T n)) (n : ℕ) : W n :=
  NativeQuadraticAnalytic.markedLabel' (fun n => (T n).A) (fun n => (mark n).val) W n

def gateWordTuple : ((i : ℕ) → gateSpace (T i)) →ₗ[ZMod 2] (∀ i, V1 (T i)) where
  toFun a i := gateSpaceEquiv (T i) (a i)
  map_add' a b := funext fun i => map_add (gateSpaceEquiv (T i)) (a i) (b i)
  map_smul' c a := funext fun i => (gateSpaceEquiv (T i)).map_smul c (a i)

def actualGateLimit : ((i : ℕ) → gateSpace (T i)) →ₗ[ZMod 2] BinaryAlgebra S :=
  first.comp (coords.symm.toLinearMap.comp ((cls (Ω : Filter ℕ) (fun n => V1 (T n))).comp (gateWordTuple T)))

include hU hunit in
theorem actualGateLimit_one :
    actualGateLimit T Ω coords (fun i => ⟨(1 : Free ((T i).A)),gateSpace_one (T i)⟩) =
      1 := by
  have hEq : gateWordTuple T (fun i => ⟨(1 : Free ((T i).A)),gateSpace_one (T i)⟩) =
      R.unit := funext fun i => (gateSpaceEquiv_one (T i)).trans (hU i).symm
  change first (coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n)) _)) = _
  rw [hEq, ← hunit, LinearEquiv.symm_apply_apply, first_unit]

local notation "eInput" => R.extensionInput coords hunit
local notation "P" => diagonalSubgroup r hr eInput

/-- The actual Section 8 transfer input uses the coordinate matrix of
the same finite root label and takes its quotient class. -/
def actualGateCoefficients (i j : Fin r) (hij : i ≠ j) :
    let _ (n : ℕ) : One (gateSpace (T n)) := gateSpaceOne (T n)
    letI := diagonalRootSystem r hr eInput
    Coefficients (A := BinaryAlgebra S) (dim := dim) (Ω := Ω) (φ := (P).subtype)
      (fun n => gateSpace (T n)) i j hij := by
  let _ (n : ℕ) : One (gateSpace (T n)) := gateSpaceOne (T n)
  letI := diagonalRootSystem r hr eInput
  refine { limit := (actualGateLimit T Ω coords).toAddMonoidHom
           one := actualGateLimit_one T r hr Ω dim R hU coords hunit
           unitAt := fun n a => R.T n (.inl i) (.inl j) (R.includeD n (gateSpaceEquiv (T n) a))
           root_lift := ?_ }
  intro a
  change TracialUnitaryQuotient.q Ω dim
      (fun n => R.T n (.inl i) (.inl j) (R.includeD n (gateSpaceEquiv (T n) (a n)))) =
      ((eInput).toBase.poly (topAllowed hij) (actualGateLimit T Ω coords a)).toMul
  exact (R.extend_cls coords hunit (topAllowed hij) (gateWordTuple T a)).symm

include hI hB in
theorem actual_gate_product_root {i j : Fin r} (hij : i ≠ j)
    (g : ∀ n, Option (ProductGate (gateSpace (T n)))) :
    ((eInput).toBase.poly (topAllowed hij) (actualGateLimit T Ω coords
       (fun n => (g n).elim 0 (output (gateSpace (T n)))))).toMul =
      ((eInput).toBase.poly (topAllowed hij) (actualGateLimit T Ω coords
        (fun n => (g n).elim 0 (left (gateSpace (T n)))) * actualGateLimit T Ω coords
        (fun n => (g n).elim 0 (right (gateSpace (T n)))))).toMul := by
  apply Eq.symm
  apply R.gate_transfer coords hunit (topAllowed hij)
  refine Eventually.of_forall fun n => ?_
  rw [hI,hB]
  change coefficientProduct 2 2 ((gateSpaceEquiv (T n)) ((g n).elim 0 (left (gateSpace (T n)))))
    ((gateSpaceEquiv (T n)) ((g n).elim 0 (right (gateSpace (T n))))) =
      firstInclude (T n) ((gateSpaceEquiv (T n)) ((g n).elim 0 (output (gateSpace (T n)))))
  cases g n with
  | none => simp
  | some x => exact gateSpace_product (T n) x

def gateRelTuple (p : ∀ n, Option {x // x ∈ (T n).rels}) (n : ℕ) : Rel (T n) :=
  (p n).elim 0 (fun x => ⟨literalRelatorVector (T n) x, Submodule.subset_span ⟨x,rfl⟩⟩)

theorem gateWordTuple_rel (p : ∀ n, Option {x // x ∈ (T n).rels}) (n : ℕ) :
    gateWordTuple T (relLabel T (fun n => gateSpace (T n)) p) n =
      (gateRelTuple T p n).val := by
  cases hp : p n with
  | none => simp [gateWordTuple,relLabel,NativeQuadraticAnalytic.relLabel',gateRelTuple,hp]
  | some x => exact by simpa only [gateWordTuple,LinearMap.coe_mk,AddHom.coe_mk,relLabel,NativeQuadraticAnalytic.relLabel',gateRelTuple,hp,
      Option.elim_some] using gateSpace_rel_label (T n) x

include hI in
theorem actual_gate_rel_root (p : ∀ n, Option {x // x ∈ (T n).rels})
    (h : ∀ a : ∀ n, Rel (T n),
      (R.root (i0 r hr) (i1 r hr) (cls (Ω : Filter ℕ) (fun n => V2 (T n))
        (fun n => relInclude (T n) (a n)))).toMul = 1) :
    ((eInput).toBase.poly (h01 r hr) (actualGateLimit T Ω coords
      (relLabel T (fun n => gateSpace (T n)) p))).toMul = 1 := by
  rw [show actualGateLimit T Ω coords (relLabel T (fun n => gateSpace (T n)) p) =
      first (coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n))
        (gateWordTuple T (relLabel T (fun n => gateSpace (T n)) p)))) from rfl]
  rw [Input.agrees_first]
  change (R.root _ _ (mapGerm _ _ _ R.includeD
    (coords (coords.symm (cls _ _ (gateWordTuple T (relLabel T (fun n => gateSpace (T n)) p))))))).toMul = 1
  rw [LinearEquiv.apply_symm_apply,mapGerm_cls]
  have he : (fun n => R.includeD n (gateWordTuple T (relLabel T (fun n => gateSpace (T n)) p) n)) =
      fun n => relInclude (T n) (gateRelTuple T p n) := by
    funext n
    rw [hI,gateWordTuple_rel]
    rfl
  rw [he]
  exact h (gateRelTuple T p)

theorem gateWordTuple_mark (mark : ∀ n, Mark (T n)) (n : ℕ) :
    gateWordTuple T (markedLabel T (fun n => gateSpace (T n)) mark) n = literalMarker (mark n) :=
  gateSpace_mark_label (T n) (mark n)

include hI in
theorem actual_gate_mark_survives (mark : ∀ n, Mark (T n))
    (h : (R.root (i0 r hr) (.inr (.inr ())) (cls (Ω : Filter ℕ) (fun n => V2 (T n))
      (actualMarkedCoeff T mark))).toMul ≠ 1) :
    ((eInput).toBase.poly (markerPair r hr).property (actualGateLimit T Ω coords
      (markedLabel T (fun n => gateSpace (T n)) mark))).toMul ≠ 1 := by
  rw [show actualGateLimit T Ω coords (markedLabel T (fun n => gateSpace (T n)) mark) =
      first (coords.symm (cls (Ω : Filter ℕ) (fun n => V1 (T n))
        (gateWordTuple T (markedLabel T (fun n => gateSpace (T n)) mark)))) from rfl]
  rw [Input.agrees_first]
  change (R.root _ _ (mapGerm _ _ _ R.includeD
    (coords (coords.symm (cls _ _ (gateWordTuple T (markedLabel T (fun n => gateSpace (T n)) mark))))))).toMul ≠ 1
  rw [LinearEquiv.apply_symm_apply,mapGerm_cls]
  have he : (fun n => R.includeD n (gateWordTuple T (markedLabel T (fun n => gateSpace (T n)) mark) n)) =
      actualMarkedCoeff T mark := by
    funext n
    rw [hI,gateWordTuple_mark]
    rfl
  rw [he]
  exact h

end
end HaltingLCS.QuadraticSelected

#print axioms HaltingLCS.QuadraticSelected.actualGateCoefficients
#print axioms HaltingLCS.QuadraticSelected.actual_gate_product_root

#print axioms HaltingLCS.QuadraticSelected.actual_gate_rel_root

#print axioms HaltingLCS.QuadraticSelected.actual_gate_mark_survives
