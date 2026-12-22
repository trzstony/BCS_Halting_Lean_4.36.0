import NativeCVYAnswerPullback
import NativeCVYGeometryExact
import NativeCVYDenseLocations
import Papers.LowTotalDegree.BCSHalting.HaltingLCSWeightedBitSoundness

set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false

namespace HaltingLCS.NativeStandaloneCVY

open Papers.LowTotalDegree Papers.LowTotalDegree.BCSHalting CVY Weighted
open NativeConcreteKernel (K lambda)
open NativeCVYAnswerPullback NativeCVYTestExposure NativeCVYDrawTransport
open NativeCVYLines NativeCVYGeometryExact NativeCVYDenseLocations
open Papers.LowTotalDegree.ProjectionPCPFieldBitNativeCodec (Modulus)
open Cslib.Quantum StrategyMatrix MixedBlock CVYBase

noncomputable section

attribute [local instance] NativeConcreteKernel.nativeFintype
  NativeConcreteKernel.nativeDecEq NativeCVYDrawTransport.nativeCharP

variable {n : ℕ} (S : Selected n)
local notation "M" => S.modulus
local notation "F₀" => K M
local notation "m₀" => manuscriptDim (n,false)
local notation "s₀" => manuscriptDim (n,true)
local notation "b₀" => bitOuterTestDegree n
local instance : Fact (Irreducible (Modulus M)) := ⟨S.irreducible⟩
local instance : Fact ((Modulus M).Monic) := ⟨S.monic⟩
local instance : Fact ((Modulus M).natDegree = manuscriptFieldBits n) := ⟨S.degree⟩

theorem field_requirement :
    8 * (m₀+s₀+1) * (b₀+1)^2 ≤ Fintype.card F₀ := by
  rw [NativeConcreteKernel.nativeField_card M]
  exact (le_max_right _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem fieldBits_pos : 0 < manuscriptFieldBits n := by
  apply Nat.clog_pos (by decide)
  have h := bitGridSide_ge_four n
  exact (show 1 < bitGridSide n by omega).trans_le (le_max_left ..)

local notation "L" => (lambda M (fieldBits_pos (n := n)))
local notation "loc" => (concreteLocations M : Fin n → Point F₀ m₀)

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
local notation "ρ" => maxDensity D

theorem pullback_probe (p : OuterQuestion F₀ n m₀ × F₀ × Point F₀ s₀) :
    pullbackAnswer M (actualReparam M) (.inr p) = id := rfl

theorem loss_transport
    (A : AliceQuestion F₀ n m₀ s₀ → POVM (Coefficients F₀ s₀) D)
    (B : BobFieldQuestion F₀ n m₀ s₀ → POVM F₀ D) (Bob : Fin n → POVM Bit D)
    (d : BitDraw F₀ n m₀ s₀) :
    cvyQuantumLoss ρ L
      (fun a => mapOutcome (pullbackAnswer M (actualReparam M) a) (A (reparamAlice M (actualReparam M) a)))
      (B ∘ reparamBobField M (actualReparam M)) Bob (testForDraw loc d) =
      cvyQuantumLoss ρ L A B Bob (reparamTest M (actualReparam M) (testForDraw loc d)) := by
  rcases d with ⟨j,l,u⟩ | ⟨⟨j,t,z⟩,o⟩
  · simp only [testForDraw,cvyQuantumLoss,reparamTest,Function.comp_apply]
    rw [← mapOutcome_id (B _), RecoveryDistance.prob_map maxDensity_psd]
    simp only [id_eq,ordinaryAnswer_eval,mapOutcome_id]
  · rcases o with _ | u
    · rcases j with l | ⟨i,v⟩
      · simp [testForDraw,cvyQuantumLoss,reparamTest,pullback_probe,mapOutcome_id]
      · by_cases h : t = 0 <;>
          simp [testForDraw,h,cvyQuantumLoss,reparamTest,pullback_probe,mapOutcome_id]
    · simp [testForDraw,cvyQuantumLoss,reparamTest,pullback_probe,mapOutcome_id]

theorem reparam_soundness (ξ : PMF (Fin n))
    (A : AliceQuestion F₀ n m₀ s₀ → POVM (Coefficients F₀ s₀) D)
    (B : BobFieldQuestion F₀ n m₀ s₀ → POVM F₀ D) (Bob : Fin n → POVM Bit D) :
    ∃ P : POVM (Fin n → Bit) D, EndToEnd.IsProjPOVM P ∧
      EndToEnd.IsProjPOVM (transposePOVM P) ∧ prob ρ P (transposePOVM P) (· ≠ ·) = 0 ∧
      bitRealExpect ξ (fun i => prob ρ P (Bob i) (fun a y => a i ≠ y)) ≤
        soundnessConstant * bitRealExpect (Weighted.testLaw ξ loc
          (manuscriptDim_pos (n,false)) (manuscriptDim_pos (n,true)))
          (cvyQuantumLoss ρ L A B Bob ∘ reparamTest M (actualReparam M)) := by
  have hq := field_requirement S
  have hs : s₀ ≤ b₀ := by
    change bitInnerDim n ≤ bitInnerDim n * 2 ^ (bitInnerDim n - 1)
    have h := Nat.mul_le_mul_left (bitInnerDim n)
      (Nat.one_le_pow (bitInnerDim n - 1) 2 (by decide))
    simpa only [mul_one] using h
  have hs' : 8 * (s₀ + 1) * (s₀ + 1)^2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr
    omega
  have hm' : 8 * (m₀ + 1) * (b₀ + 1)^2 ≤ Fintype.card F₀ := by
    apply le_trans _ hq
    gcongr
    omega
  obtain ⟨P,hP,hPT,hEq,hBound⟩ :=
    Weighted.soundness (m := m₀) (s := s₀) (b := b₀) ξ
      (manuscriptDim_pos (n,false)) (manuscriptDim_pos (n,true))
      (by rfl) (.inr hs') (.inr hm') loc L
      (fun a => mapOutcome (pullbackAnswer M (actualReparam M) a) (A (reparamAlice M (actualReparam M) a)))
      (B ∘ reparamBobField M (actualReparam M)) Bob
  refine ⟨P,hP,hPT,hEq,?_⟩
  unfold Weighted.testLaw at hBound ⊢
  rw [bitRealExpect_map] at hBound ⊢
  convert hBound using 2
  apply congrArg (bitRealExpect (Weighted.drawLaw ξ (manuscriptDim_pos (n,false))
    (manuscriptDim_pos (n,true))))
  funext d
  exact (loss_transport S A B Bob d).symm


end
end HaltingLCS.NativeStandaloneCVY

#print axioms HaltingLCS.NativeStandaloneCVY.reparam_soundness
