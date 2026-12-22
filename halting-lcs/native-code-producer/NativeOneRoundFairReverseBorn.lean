import NativeOneRoundPhysicalScore
import NativeOneRoundFairTags
import NativeOneRoundGateTable
import NativeFairCommonDimension
import NativePackedBornCompression
import NativeAdaptivePhysicalRE

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace HaltingLCS.NativeAdaptiveTranscript

open Matrix NativeSequentialUnitaryDensity NativeMIPFairGame
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

noncomputable section

private def boundedQuestion (V : OneRound) (w : Input) (n : ℕ) :
    Fin (nQuestion V w) :=
  ⟨n % nQuestion V w, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Every simultaneous finite-dimensional strategy has a common-dimensional
physical realization by history-local unitaries and modulo readout. -/
theorem realizes_fair_born (V : OneRound) (w : Input) (S₀ : S (data V w)) :
    ∃ d : ℕ, 0 < d ∧ ∃ U : Gates d, (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∃ v : Basis (ofOneRound V) w d → ℂ, v ≠ 0 ∧ energy v = 1 ∧
        ∀ (s : seedType V w) (i j : Fin (AnswerCount V w)),
          bornTerm V w d U v (V.alice (w,s.val)) (V.bob (w,s.val)) i j =
            (star S₀.ψ ⬝ᵥ ((S₀.PA.M (aliceTag V w s)
              (finCongr (nAnswer_eq V w).symm i) ⊗ₖ S₀.PB.M (bobTag V w s)
              (finCongr (nAnswer_eq V w).symm j)) *ᵥ S₀.ψ)).re := by
  classical
  obtain ⟨m,hm,z,hz,P,Q,hPQ⟩ := common_dimension (data V w) S₀
  let a := AnswerCount V w
  have ha : 0 < a := by change 0 < 2^V.answerBits w; positivity
  let d := m*a
  let b0 : Fin a := ⟨0,ha⟩
  let ea : Fin a ≃ Fin (nAnswer V w) := finCongr (nAnswer_eq V w).symm
  let EA (x : ℕ) (b : Fin a) : Matrix (Fin m) (Fin m) ℂ :=
    (P (boundedQuestion V w (xTag x))).effect (ea b)
  let EB (y : ℕ) (b : Fin a) : Matrix (Fin m) (Fin m) ℂ :=
    (Q (boundedQuestion V w (yTag y))).effect (ea b)
  have hA (x : ℕ) : (∑ b, EA x b) = 1 :=
    (ea.sum_comp _).trans (P (boundedQuestion V w (xTag x))).complete
  have hB (x : ℕ) : (∑ b, EB x b) = 1 :=
    (ea.sum_comp _).trans (Q (boundedQuestion V w (yTag x))).complete
  choose UA hUA hEA using fun x : ℕ =>
    exists_packed_unitary b0 (EA x) (fun b => (P (boundedQuestion V w (xTag x))).positive (ea b)) (hA x)
  choose UB hUB hEB using fun y : ℕ =>
    exists_packed_unitary b0 (EB y) (fun b => (Q (boundedQuestion V w (yTag y))).positive (ea b)) (hB y)
  let U : Gates d := gatesOf UA UB
  let z' : Fin d × Fin d → ℂ := packedState m a b0 z
  let v : Basis (ofOneRound V) w d → ℂ := z' ∘ finTwoArrowEquiv (Fin d)
  have hzE : energy z = 1 := by rw [energy_born,hz]; rfl
  have zv : v ∘ (finTwoArrowEquiv (Fin d)).symm = z' := by
    funext i; simp [v,Function.comp_apply]
  have hv : energy v = 1 := by
    rw [← reindex_energy (finTwoArrowEquiv (Fin d)) v]
    change energy (v ∘ (finTwoArrowEquiv (Fin d)).symm) = 1
    rw [zv,show z' = packedState m a b0 z from rfl,packedState_energy,hzE]
  have hvn : v ≠ 0 := by
    intro he; simp [he,energy] at hv
  refine ⟨d,Nat.mul_pos hm ha,U,gatesOf_unitary UA UB hUA hUB,v,hvn,hv,?_⟩
  intro s i j
  unfold bornTerm
  rw [zv]
  have hl (x : ℕ) : U (leftTag x) = UA x := gatesOf_left UA UB x
  have hr (x : ℕ) : U (rightTag x) = UB x := gatesOf_right UA UB x
  rw [hl,hr,show z' = packedState m a b0 z from rfl,packedState_born,hEA,hEB]
  have hAq : boundedQuestion V w (xTag (V.alice (w,s.val))) = aliceTag V w s := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (aliceTag V w s).isLt
  have hBq : boundedQuestion V w (yTag (V.bob (w,s.val))) = bobTag V w s := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (bobTag V w s).isLt
  simp only [EA,EB,hAq,hBq]
  exact hPQ _ _ _ _

end
end HaltingLCS.NativeAdaptiveTranscript
#print axioms HaltingLCS.NativeAdaptiveTranscript.realizes_fair_born
