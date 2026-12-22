import NativeGeneralComparisonActualKeys
import NativeActualComparisonColumns
import NativeCVYHonestConcrete
import NativeCVYHonestQuestion
import NativeShortHonestCatalogue

/-! The exact typed label/readout equivalence for the emitted CVY and
short questions, given the already certified dense honest assignments
to the original ambient dual basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4200

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY
open CVYBase (Binary)
open HaltingLCSCodeView (Views Word restrict)
open NativeConcreteKernel (K wire)
open NativeCVYGeometryExact (Selected)
open NativeCVYLines (manuscriptFieldBits)
open NativeCVYConcreteExposure (realAliceKey realBobKey realBobFieldKey)
open NativeCVYHonestConcrete (aliceLinear bobLinear aliceLinear_eval bobLinear_eval
    mathematicalAlice mathematicalBob aliceAnswer_real bobAnswer_real bobBitAnswer_real)
open NativeCVYHonestState (actualGeom)
open NativeCVYHonestCatalogue (aliceQuestion bobQuestion rows answer)
open NativeCVYHonestAnswers (State actualAssignment aliceAnswer bobAnswer)
open NativeActualComparisonChart (chart basis legalCoordinates legalCoordinates_boolWire
    coefficientCoordinates_wire wire_chart_field)
open NativeCodeFourierWords (rowOf)
open NativeHonestDualCatalogue (honestRows rowVec_rowOf)
open NativeBinarySelection (rowVec rowVec_getElem)
open NativeNestedHonestTable (gather gather_length gather_getD)
open NativeOrderedViewFidelity (Witness index_bound)
open NativeLegalViewPackets (CoefficientView)
open NativeShortHonestCatalogue (question)
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype NativeConcreteKernel.nativeDecEq

variable {n u : ℕ} (P : Selected n)
local notation "M" => P.modulus
local notation "F₀" => K M
local notation "m₀" => bitOuterDim n
local notation "s₀" => bitInnerDim n

local instance : Fact (Irreducible (Modulus M)) := ⟨P.irreducible⟩
local instance : Fact (Modulus M).Monic := ⟨P.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨P.degree⟩

variable {R : Type} [Fintype R] (V : Views n R) (viewCode : R ↪ ℕ)
variable (views : R → CoefficientView) (w : ∀ r, Witness V r (views r))
variable (hw : ∀ r, (views r).2.2.2.1.2.2.length = (views r).2.2.1.length)
variable (he : 0 < manuscriptFieldBits n)
variable (g : Binary u →ₗ[ZMod 2] Word n) (hg : ∀ x r, restrict V r (g x) ∈ V.legal r)

local notation "C" => chart M V s₀ views w hw he
local notation "AID" => actualLeftCode P viewCode
local notation "BID" => actualRightCode P

def denseBasisRows (g : Binary u →ₗ[ZMod 2] Word n) : List (List Bool) :=
  List.ofFn (fun i : Fin u => rowOf (g (Pi.single i 1)))

def denseBasisStates (g : Binary u →ₗ[ZMod 2] Word n) : List State :=
  List.ofFn (fun i : Fin u => actualAssignment n (rowOf (g (Pi.single i 1))))

theorem cvy_aliceQuestion_chart (a : AliceQuestion F₀ n m₀ s₀) (budget : ℕ) :
    aliceQuestion (((actualGeom n,budget),denseBasisStates g),realAliceKey P a) =
      leftQuestionRows C AID g hg (aliceLinear P) (.inl a) budget := by
  change (budget, (s₀+1)*manuscriptFieldBits n,false, AID (.inl a),
    rows (denseBasisStates g,.inl (realAliceKey P a))) =
    (budget, (s₀+1)*manuscriptFieldBits n,false,AID (.inl a),
      honestRows (numericAnswer (leftIndex C (.inl a)) (honestLeft C g hg (aliceLinear P) (.inl a))))
  apply congrArg (fun xs => (budget,(s₀+1)*manuscriptFieldBits n,false,AID (.inl a),xs))
  rw [rows,denseBasisStates,List.map_ofFn,honestRows]
  apply congrArg List.ofFn
  funext i
  let x := g (Pi.single i 1)
  change aliceAnswer (actualAssignment n (rowOf x),realAliceKey P a) =
    rowOf ((C).coeff (aliceLinear P a x))
  have hx : mathematicalAlice P (rowOf x) a = aliceLinear P a x :=
    (aliceLinear_eval P (rowOf x) a).symm.trans
      (congrArg (fun y : Word n => aliceLinear P a y) (rowVec_rowOf x))
  let pack := fun y : Coefficients F₀ s₀ => (List.ofFn (fun j => wire M (y j))).flatten
  calc
    _ = pack (mathematicalAlice P (rowOf x) a) := aliceAnswer_real P (rowOf x) a
    _ = pack (aliceLinear P a x) := congrArg pack hx
    _ = _ := (coefficientCoordinates_wire M s₀ _).symm

theorem cvy_bobFieldQuestion_chart (b : BobFieldQuestion F₀ n m₀ s₀) (budget : ℕ) :
    bobQuestion (((actualGeom n,budget),denseBasisStates g),realBobFieldKey P b) =
      rightQuestionRows C BID g (bobLinear P) (.inl b) budget := by
  have hwidth :
      NativeCVYHonestCatalogue.bobWidth (actualGeom n,realBobFieldKey P b) =
        manuscriptFieldBits n := by cases b <;> rfl
  unfold bobQuestion
  rw [hwidth]
  change (budget,manuscriptFieldBits n,true,BID (.inl b),
    rows (denseBasisStates g,.inr (realBobFieldKey P b))) =
    (budget,manuscriptFieldBits n,true,BID (.inl b),
      honestRows (numericAnswer (rightIndex C (.inl b)) (honestRight C g (bobLinear P) (.inl b))))
  apply congrArg (fun xs => (budget,manuscriptFieldBits n,true,BID (.inl b),xs))
  rw [rows,denseBasisStates,List.map_ofFn,honestRows]
  apply congrArg List.ofFn
  funext i
  let x := g (Pi.single i 1)
  change bobAnswer (actualAssignment n (rowOf x),realBobFieldKey P b) =
    rowOf ((C).field (bobLinear P b x))
  have hx : mathematicalBob P (rowOf x) b = bobLinear P b x :=
    (bobLinear_eval P (rowOf x) b).symm.trans
      (congrArg (fun y : Word n => bobLinear P b y) (rowVec_rowOf x))
  calc
    _ = wire M (mathematicalBob P (rowOf x) b) := bobAnswer_real P (rowOf x) b
    _ = wire M (bobLinear P b x) := congrArg (wire M) hx
    _ = _ := wire_chart_field M _

theorem cvy_bobBitQuestion_chart (j : Fin n) (budget : ℕ) :
    bobQuestion (((actualGeom n,budget),denseBasisStates g),realBobKey P (.inr j)) =
      rightQuestionRows C BID g (bobLinear P) (.inr j) budget := by
  change (budget,1,true,BID (.inr j),rows (denseBasisStates g,.inr (realBobKey P (.inr j)))) =
    (budget,1,true,BID (.inr j),
      honestRows (numericAnswer (rightIndex C (.inr j)) (honestRight C g (bobLinear P) (.inr j))))
  apply congrArg (fun xs => (budget,1,true,BID (.inr j),xs))
  rw [rows,denseBasisStates,List.map_ofFn,honestRows]
  apply congrArg List.ofFn
  funext i
  let x := g (Pi.single i 1)
  change bobAnswer (actualAssignment n (rowOf x),realBobKey P (.inr j)) =
    [Papers.LowTotalDegree.Tuple.nativeFieldBit (x j)]
  rw [bobBitAnswer_real, List.getD_eq_getElem _ _ (by simp [rowOf])]
  simp only [rowOf,List.getElem_ofFn]

theorem shortQuestion_chart (r : R) (hTag : viewCode r = (views r).2.1) :
    question (views r,denseBasisRows g) =
      leftQuestionRows C AID g hg (aliceLinear P) (.inr r) (views r).1 := by
  let vr := views r
  let b := (basis vr).length
  have hid : 2*vr.2.1+1 = AID (.inr r) := by
    change 2*(views r).2.1+1 = 2*viewCode r+1
    rw [hTag]
  unfold question NativeShortHonestCatalogue.fromPrepared
  change (vr.1,b,false,2*vr.2.1+1,_) = _
  rw [hid]
  change (vr.1,b,false,AID (.inr r),_) =
    (vr.1,b,false,AID (.inr r),honestRows
      (numericAnswer (leftIndex C (.inr r)) (honestLeft C g hg (aliceLinear P) (.inr r))))
  apply congrArg (fun xs => (vr.1,b,false,AID (.inr r),xs))
  rw [NativeShortHonestCatalogue.answers,denseBasisRows,List.map_ofFn,honestRows]
  apply congrArg List.ofFn
  funext i
  let x := g (Pi.single i 1)
  let a : V.legal r := ⟨restrict V r x,hg _ _⟩
  let xs := gather (rowOf x,vr.2.2.1)
  have hx : xs.length = vr.2.2.1.length := gather_length _ _
  have hu (j : Fin vr.2.2.1.length) :
      rowVec vr.2.2.1.length xs j = a.val (Fin.cast (w r).size_eq j) := by
    have hi : vr.2.2.1.get j < n := index_bound V (w r) _ (List.get_mem ..)
    change _ = x (V.index r (Fin.cast (w r).size_eq j))
    have hval : (⟨vr.2.2.1.get j,hi⟩ : Fin n) = V.index r (Fin.cast (w r).size_eq j) :=
      Fin.ext ((w r).exactIndex j)
    rw [← hval, ← congrFun (rowVec_rowOf x) (⟨vr.2.2.1.get j,hi⟩ : Fin n)]
    rw [rowVec_getElem hx,rowVec_getElem (by simp [rowOf])]
    simp only [xs,gather,List.getElem_map,List.get_eq_getElem]
    rw [List.getD_eq_getElem _ _ (by simpa [rowOf] using hi)]
  change NativeLegalCoordinates.coordinates (basis vr,xs) =
    List.ofFn (fun j => decide (legalCoordinates V (w r) (hw r) a j = 1))
  exact legalCoordinates_boolWire V (w r) (hw r) a xs hx hu

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.cvy_aliceQuestion_chart
#print axioms HaltingLCS.NativeGeneralComparison.cvy_bobFieldQuestion_chart
#print axioms HaltingLCS.NativeGeneralComparison.cvy_bobBitQuestion_chart
#print axioms HaltingLCS.NativeGeneralComparison.shortQuestion_chart
