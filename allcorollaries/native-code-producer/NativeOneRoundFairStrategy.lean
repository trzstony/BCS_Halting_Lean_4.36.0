import NativeOneRoundFairForward
import NativeOneRoundFairTags
import NativeMIPAdaptiveSyntax
import NativeAdaptivePhysicalPath

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix MIPRE NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker
noncomputable section

def fairAnswerEquiv (V : OneRound) (w : Input) :
    Fin (nAnswer V w) ≃ Fin (2 ^ V.answerBits w) :=
  finCongr (nAnswer_eq V w)

theorem fairAnswerEquiv_val (V : OneRound) (w : Input) (a : Fin (nAnswer V w)) :
    (fairAnswerEquiv V w a).val = a.val := rfl

def fairHistoryGate (V : OneRound) (w : Input) (d : ℕ) (U : Gates d) (p : ℕ)
    (x : Fin (nQuestion V w)) : Matrix (Fin d) (Fin d) ℂ :=
  U (Encodable.encode (p, ([] : History), x.val / 2))

def fairPVM (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ) (p : ℕ) :
    ProjectiveMeasurement (Fin (nQuestion V w)) (Fin (nAnswer V w)) (Matrix (Fin d) (Fin d) ℂ) :=
  let M := unitaryPVM d (2 ^ V.answerBits w) (by positivity)
    (fairHistoryGate V w d U p) (fun x => hU _)
  { M := fun x a => M.M x (fairAnswerEquiv V w a)
    selfAdjoint := fun x a => M.selfAdjoint x _
    projective := fun x a => M.projective x _
    normalized := fun x => (Fintype.sum_equiv (fairAnswerEquiv V w) _ _ (fun _ => rfl)).trans (M.normalized x) }

def physicalFairVector (V : OneRound) (w : Input) (d : ℕ) (v : Basis (ofOneRound V) w d → ℂ) :
    (Fin d × Fin d) → ℂ := fun i => v ((finTwoArrowEquiv (Fin d)).symm i)

theorem physicalFairVector_ne (V : OneRound) (w : Input) (d : ℕ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0) : physicalFairVector V w d v ≠ 0 := by
  intro h
  apply hv
  funext i
  let j : Fin 2 → Fin d := i
  have hh := congrFun h (finTwoArrowEquiv (Fin d) j)
  change v ((finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d) j)) = 0 at hh
  rw [Equiv.symm_apply_apply] at hh
  exact hh

def fairStrategyOfPhysical (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (hU : ∀ h, U h ∈ Matrix.unitaryGroup _ ℂ)
    (v : Basis (ofOneRound V) w d → ℂ) (hv : v ≠ 0) : S (data V w) where
  dA := d
  dB := d
  ψ := normalizedVector (physicalFairVector V w d v)
  ψ_unit := normalizedVector_unit _ (physicalFairVector_ne V w d v hv)
  PA := fairPVM V w d U hU 0
  PB := fairPVM V w d U hU 1

theorem fairGate_alice (V : OneRound) (w : Input) (d : ℕ) (U : Gates d) (i : seedType V w) :
    fairHistoryGate V w d U 0 (aliceTag V w i) =
      U (Encodable.encode (0, ([] : History), V.alice (w,i.val))) := by
  unfold fairHistoryGate aliceTag xTag
  congr 1
  simp

theorem fairGate_bob (V : OneRound) (w : Input) (d : ℕ) (U : Gates d) (i : seedType V w) :
    fairHistoryGate V w d U 1 (bobTag V w i) =
      U (Encodable.encode (1, ([] : History), V.bob (w,i.val))) := by
  unfold fairHistoryGate bobTag yTag
  congr 1
  rw [Nat.mul_add_div (by decide : 0 < 2)]
  simp

end
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.fairStrategyOfPhysical
