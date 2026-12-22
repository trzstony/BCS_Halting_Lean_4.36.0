import NativeFreshRegisterPhysicalPath
import NativeAdaptiveUnitaryLegalLift

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeFreshRegister
open Matrix NativeSequentialUnitaryDensity NativeAdaptiveTranscript
open Papers.LowTotalDegree.BCSHalting.VidickDilation
open scoped BigOperators
noncomputable section

variable {P T H B : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype T] [DecidableEq T] [DecidableEq H]

def singleRefineFinOne (l : List (PublicEvent P T H B)) :
    List (LocalEvent P T H (B × Fin 1)) :=
  l.map fun (pt,h,b) => (pt,h,b,(0 : Fin 1))

theorem singleRefineFinOne_public (l : List (PublicEvent P T H B)) :
    (singleRefineFinOne l).map (publicOf Prod.fst) = l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨pt,h,b⟩
    change (pt,h,b) :: (singleRefineFinOne l).map (publicOf Prod.fst) = (pt,h,b) :: l
    rw [ih]

theorem singleRefineFinOne_unique (m : List (LocalEvent P T H (B × Fin 1))) :
    singleRefineFinOne (m.map (publicOf Prod.fst)) = m := by
  induction m with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨pt,h,b,u⟩
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    change (pt,h,b,(0 : Fin 1)) :: singleRefineFinOne (l.map (publicOf Prod.fst)) = (pt,h,b,(0 : Fin 1)) :: l
    rw [ih]

theorem refinements_finOne (l : List (PublicEvent P T H B)) :
    refinements (A := B × Fin 1) Prod.fst l = {singleRefineFinOne l} := by
  classical
  ext m
  rw [mem_refinements,Finset.mem_singleton]
  constructor
  · intro h
    rw [← h,singleRefineFinOne_unique]
  · rintro rfl
    exact singleRefineFinOne_public l

def unitaryInstrumentFinOne (V : Verifier) (w : Input) (d : ℕ) (U : Gates d) :
    ℕ → Fin (V.answerCount w) × Fin 1 → Matrix (Fin d) (Fin d) ℂ :=
  fun h a => answerProjector d (V.answerCount w) a.1 * U h

theorem unitaryInstrumentFinOne_complete (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ unitaryGroup _ ℂ) (h : ℕ) :
    ∑ a, (unitaryInstrumentFinOne V w d U h a)ᴴ * unitaryInstrumentFinOne V w d U h a = 1 := by
  have ha : 0 < V.answerCount w := by unfold Verifier.answerCount; positivity
  calc
    _ = ∑ b : Fin (V.answerCount w), (answerProjector d _ b * U h)ᴴ * (answerProjector d _ b * U h) :=
      Fintype.sum_equiv (Equiv.prodUnique (Fin (V.answerCount w)) (Fin 1)) _ _ (fun a => rfl)
    _ = 1 := answerKraus_complete d _ ha (U h) (hU h)

theorem unitaryInstrumentFinOne_path (V : Verifier) (w : Input) (d : ℕ) (U : Gates d)
    (l : List (TaggedPublic V w T)) :
    localOldPath (unitaryInstrumentFinOne V w d U) (singleRefineFinOne l) =
      physicalPath V w d U (forgetSlots l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨⟨p,t⟩,h,b⟩
    change localUnrefined p (unitaryInstrumentFinOne V w d U h (b,(0 : Fin 1))) *
      localOldPath (unitaryInstrumentFinOne V w d U) (singleRefineFinOne l) =
      eventLift V w d (h,p.val,b.val) (U h) * physicalPath V w d U (forgetSlots l)
    rw [ih]
    congr 1
    ext i j
    simp only [eventLift,p.isLt,dite_true,unitaryInstrumentFinOne,localUnrefined]
    exact (answerKraus_lift p d _ b (U h) i j).symm

end
end HaltingLCS.NativeFreshRegister
#print axioms HaltingLCS.NativeFreshRegister.refinements_finOne
#print axioms HaltingLCS.NativeFreshRegister.unitaryInstrumentFinOne_complete
#print axioms HaltingLCS.NativeFreshRegister.unitaryInstrumentFinOne_path
