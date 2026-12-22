import NativeGeneralComparisonTypedPacketCost

/-! Compose the exact emitted core expectation with all three independent
Fourier mask draws. Only supported tests need admissible packet budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace HaltingLCS.NativeGeneralComparison

open Papers.LowTotalDegree.BCSHalting
open CVY CVY.Weighted
open HaltingLCSCodeView (Views CombinedTest)
open CVYFullWordWalk (Word)
open NativeCVYOccurrenceLaw (expectation mass)
open NativeCodeFourierTickets (Packet forTable)
open NativeCodeFourierWords (Name)
open scoped BigOperators

noncomputable section

theorem expect_eq_on_support {T : Type} [Fintype T] (p : PMF T) (f g : T → ℝ)
    (h : ∀ t ∈ p.support, f t = g t) :
    bitRealExpect p f = bitRealExpect p g := by
  unfold bitRealExpect
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ p.support
  · rw [h t ht]
  · have hz : p t = 0 := by
      simpa only [PMF.mem_support_iff,not_ne_iff] using ht
    simp only [hz,ENNReal.toReal_zero,zero_mul]

variable {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [Fintype R]
variable {k m s : ℕ} {V : Views k R} (C : Chart F s V)
variable (aCode : AQuestion F k m s R ↪ ℕ) (bCode : BobQuestion F k m s ↪ ℕ)
variable (ps : List Packet) (δ : PMF (CombinedTest V F m s))
variable (budget : CombinedTest V F m s → ℕ)

local notation "enc" => nameWire C aCode bCode
local notation "core" => (fun t => typedPacketCore C aCode bCode (budget t) t)

theorem forTable_chart_word_cost
    (hCore : ∀ c : PacketCore → ℝ, expectation (ps.map (fun p => (getCore p,p.2.2.2))) c =
      bitRealExpect δ (c ∘ core))
    (hAdmit : ∀ p ∈ ps, 2^NativeCodeMaskDraws.totalWidth p.2.1 ≤ p.2.1.1)
    (f : Word Name → ℝ) :
    expectation (forTable ps) f =
      bitRealExpect (fourierDrawLaw C δ) (fun d => f (renameWord enc (fourierWord C d))) := by
  rw [forTable_expectation,hCore,fourierDrawLaw_exact]
  have hn (p : Packet) (_ : p ∈ ps) : 0 ≤ mass p.2.2.2 := by unfold mass; positivity
  have ht : (ps.map (fun p => mass p.2.2.2)).sum = 1 := by
    have h := hCore (fun _ => 1)
    simpa only [expectation,List.map_map,Function.comp_def,mul_one,realExpect_const] using h
  apply expect_eq_on_support
  intro t hm
  obtain ⟨p,hp,he⟩ := supported_core_is_emitted ps δ core hn ht hCore t hm
  have hwidth := hAdmit p hp
  change 2^NativeCodeMaskDraws.totalWidth (getCore p).2.1 ≤ (getCore p).2.1.1 at hwidth
  rw [he] at hwidth
  exact typedPacketCore_cost C aCode bCode (budget t) t f hwidth

end
end HaltingLCS.NativeGeneralComparison

#print axioms HaltingLCS.NativeGeneralComparison.forTable_chart_word_cost
