import NativeOneRoundPhysicalBranch
import NativeMIPAdaptiveScore

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace HaltingLCS.NativeAdaptiveTranscript
open Matrix NativeSequentialUnitaryDensity
open scoped BigOperators Kronecker

noncomputable section

def bornTerm (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (v : Basis (ofOneRound V) w d → ℂ) (x y : ℕ) (a b : Fin (AnswerCount V w)) : ℝ :=
  let z := v ∘ (finTwoArrowEquiv (Fin d)).symm
  (star z ⬝ᵥ (((U (leftTag x))ᴴ * answerProjector d _ a * U (leftTag x)) ⊗ₖ
    ((U (rightTag y))ᴴ * answerProjector d _ b * U (rightTag y)) *ᵥ z)).re

theorem oneRound_physicalScore_eq_born (V : OneRound) (w : Input) (d : ℕ) (U : Gates d)
    (v : Basis (ofOneRound V) w d → ℂ) :
    physicalScore (ofOneRound V) w d U v =
      (∑ s : Fin (2^V.seedBits w), ∑ a : Fin (AnswerCount V w), ∑ b : Fin (AnswerCount V w),
        if V.accept ((w,s.val),(a.val,b.val)) then
          bornTerm V w d U v (V.alice (w,s.val)) (V.bob (w,s.val)) a b else 0) /
      ((2^V.seedBits w : ℕ) * energy v) := by
  unfold physicalScore pathScore
  simp only [List.map_map]
  change (((ofOneRound V).acceptedPaths w).map (fun p =>
    (↑(((ofOneRound V).seedCount w : ℚ)⁻¹) : ℝ) *
      energy (physicalPath (ofOneRound V) w d U p *ᵥ v))).sum / energy v = _
  rw [oneRound_path_sum]
  have hseed : (ofOneRound V).seedCount w = 2 ^ V.seedBits w := rfl
  rw [hseed]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  change (∑ s : Fin (2^V.seedBits w), ∑ a : Fin (AnswerCount V w), ∑ b : Fin (AnswerCount V w),
      if V.accept ((w,s.val),(a.val,b.val)) then (((2^V.seedBits w : ℕ) : ℝ)⁻¹) *
        energy (physicalPath (ofOneRound V) w d U
        [(rightTag (V.bob (w,s.val)),1,b.val),(leftTag (V.alice (w,s.val)),0,a.val)] *ᵥ v)
      else 0) / energy v = _
  simp_rw [show ∀ (s : Fin (2 ^ V.seedBits w)) (a b : Fin (AnswerCount V w)),
      energy (physicalPath (ofOneRound V) w d U
        [(rightTag (V.bob (w,s.val)),1,b.val),(leftTag (V.alice (w,s.val)),0,a.val)] *ᵥ v) =
      bornTerm V w d U v (V.alice (w,s.val)) (V.bob (w,s.val)) a b from
    fun s a b => oneRound_physicalBranch_born V w d U _ _ a b v]
  have hfactor :
      (∑ s : Fin (2^V.seedBits w), ∑ a : Fin (AnswerCount V w), ∑ b : Fin (AnswerCount V w),
        if V.accept ((w,s.val),(a.val,b.val)) then (((2^V.seedBits w : ℕ) : ℝ)⁻¹) *
          bornTerm V w d U v (V.alice (w,s.val)) (V.bob (w,s.val)) a b else 0) =
      (((2^V.seedBits w : ℕ) : ℝ)⁻¹) *
      (∑ s : Fin (2^V.seedBits w), ∑ a : Fin (AnswerCount V w), ∑ b : Fin (AnswerCount V w),
        if V.accept ((w,s.val),(a.val,b.val)) then
          bornTerm V w d U v (V.alice (w,s.val)) (V.bob (w,s.val)) a b else 0) := by
    simp only [Finset.mul_sum,mul_ite,mul_zero]
  rw [hfactor]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  push_cast
  ring

end
end HaltingLCS.NativeAdaptiveTranscript

#print axioms HaltingLCS.NativeAdaptiveTranscript.oneRound_physicalScore_eq_born
