import NativeMIPAdaptiveSyntax
import NativeAdaptivePhysicalPath
import NativeOneRoundBranch

set_option autoImplicit false
set_option maxHeartbeats 180000
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix NativeSequentialUnitaryDensity
open scoped Kronecker

noncomputable section
def leftTag (x : ℕ) : ℕ := Encodable.encode ((0 : ℕ), ([] : History), x)
def rightTag (y : ℕ) : ℕ := Encodable.encode ((1 : ℕ), ([] : History), y)

abbrev AnswerCount (V : OneRound) (w : Input) := (ofOneRound V).answerCount w

def lKraus (V : OneRound) (w : Input) (d : ℕ) (U : Gates d) (x : ℕ)
    (a : Fin (AnswerCount V w)) : Matrix (Fin d) (Fin d) ℂ :=
  answerProjector d _ a * U (leftTag x)

def rKraus (V : OneRound) (w : Input) (d : ℕ) (U : Gates d) (y : ℕ)
    (b : Fin (AnswerCount V w)) : Matrix (Fin d) (Fin d) ℂ :=
  answerProjector d _ b * U (rightTag y)

theorem left_event (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (x : ℕ) (a : Fin (AnswerCount V w)) :
    eventLift (ofOneRound V) w d (leftTag x,0,a.val) (U (leftTag x)) =
      leftLift d (lKraus V w d U x a) := by
  unfold eventLift
  rw [dite_eq_left (show (0 : ℕ) < (ofOneRound V).provers w by change 0 < 2; decide)]
  ext i j
  exact answerKraus_lift (0 : Fin 2) d (AnswerCount V w) a (U (leftTag x)) i j

theorem right_event (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (y : ℕ) (b : Fin (AnswerCount V w)) :
    eventLift (ofOneRound V) w d (rightTag y,1,b.val) (U (rightTag y)) =
      rightLift d (rKraus V w d U y b) := by
  unfold eventLift
  rw [dite_eq_left (show (1 : ℕ) < (ofOneRound V).provers w by change 1 < 2; decide)]
  ext i j
  exact answerKraus_lift (1 : Fin 2) d (AnswerCount V w) b (U (rightTag y)) i j

theorem oneRound_physicalPath_tensor (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (x y : ℕ) (a b : Fin (AnswerCount V w)) :
    let e := (finTwoArrowEquiv (Fin d)).symm
    (physicalPath (ofOneRound V) w d U [(rightTag y,1,b.val),(leftTag x,0,a.val)]).submatrix e e =
      lKraus V w d U x a ⊗ₖ rKraus V w d U y b := by
  dsimp only [physicalPath,pathOp,Prod.fst]
  rw [mul_one,left_event,right_event]
  exact ordered_branch_reindex d _ _

theorem oneRound_physicalBranch_born (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (x y : ℕ) (a b : Fin (AnswerCount V w)) (v : Basis (ofOneRound V) w d → ℂ) :
    let v' := v ∘ (finTwoArrowEquiv (Fin d)).symm
    energy (physicalPath (ofOneRound V) w d U [(rightTag y,1,b.val),(leftTag x,0,a.val)] *ᵥ v) =
      (star v' ⬝ᵥ (((U (leftTag x))ᴴ * answerProjector d _ a * U (leftTag x)) ⊗ₖ
        ((U (rightTag y))ᴴ * answerProjector d _ b * U (rightTag y)) *ᵥ v')).re := by
  let e : Basis (ofOneRound V) w d ≃ Fin d × Fin d := finTwoArrowEquiv (Fin d)
  let T := physicalPath (ofOneRound V) w d U [(rightTag y,1,b.val),(leftTag x,0,a.val)]
  let v' := v ∘ e.symm
  have he : T.submatrix e.symm e.symm = lKraus V w d U x a ⊗ₖ rKraus V w d U y b :=
    oneRound_physicalPath_tensor V w d U x y a b
  have hm : (T.submatrix e.symm e.symm) *ᵥ v' = (T *ᵥ v) ∘ e.symm := by
    rw [Matrix.submatrix_mulVec_equiv T v' e.symm e.symm]
    have h : v' ∘ e = v := funext fun i => by simp [v',Function.comp_apply]
    rw [Equiv.symm_symm,h]
  have hnorm : energy ((T.submatrix e.symm e.symm) *ᵥ v') = energy (T *ᵥ v) := by
    rw [hm]
    exact reindex_energy e _
  change energy (T *ᵥ v) = _
  rw [← hnorm,he,tensor_branch_energy]
  simp only [lKraus,rKraus,outcome_effect]
  rfl

end
end HaltingLCS.NativeAdaptiveTranscript

#print axioms HaltingLCS.NativeAdaptiveTranscript.oneRound_physicalBranch_born
