import CompactAffineTransport
import Mathlib.Tactic

set_option maxHeartbeats 600000
namespace HaltingLCS.NativeRevisionRepetitionCore
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open CompactAffineTransport RepetitionGapArithmetic
/-- The ported repetition theorem's exact interface; this is a proposition,
not an axiom. The revised endpoint supplies its proof from Part08. -/
def Exponential : Prop :=
    ∃ c : ℝ, 0 < c ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        (G : Game X Y A B), Nonempty A → Nonempty B →
        0 < 1 - entangledValue G → ∀ n : ℕ, 0 < n →
          repeatedEntangledValue G n ≤
            Real.exp (-(c * ((1 - entangledValue G)^13 /
              ((1 - entangledValue G) + Real.log ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))))) * (n : ℝ))

theorem exp_threshold (rate target : ℝ) (hRate : 0 < rate) (ht : 0 < target) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, ∀ a ≥ rate, Real.exp (-a * (k : ℝ)) ≤ target := by
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (max 0 (-Real.log target / rate))
  have hpos : 0 < k₀ := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left 0 _) hk₀)
  refine ⟨k₀,hpos,?_⟩
  intro k hk a ha
  have hkReal : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hThreshold : -Real.log target / rate ≤ (k : ℝ) :=
    (le_max_right 0 _).trans (hk₀.le.trans hkReal)
  have hLog := (div_le_iff₀ hRate).mp hThreshold
  have hLog' : -Real.log target ≤ a * (k : ℝ) := by
    exact (by simpa only [mul_comm (k : ℝ) rate] using hLog :
      -Real.log target ≤ rate * (k : ℝ)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
  exact (Real.exp_le_exp.mpr (by linarith only [hLog'])).trans_eq (Real.exp_log ht)

theorem all_large_repetitions_below_of_exponential (hExp : Exponential) (gap target : ℝ)
    (hg : 0 < gap) (ht : 0 < target) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        gap ≤ 1 - entangledValue (BaseGame.game D) →
        entangledValue (repeatedCompact D h₃ k) ≤ target := by
  obtain ⟨c,hc,hrep⟩ := hExp
  let rate := c * (gap / 8)^13
  have hRate : 0 < rate := by dsimp [rate]; positivity
  obtain ⟨k₀,hpos,H⟩ := exp_threshold rate target hRate ht
  refine ⟨k₀,hpos,?_⟩
  intro k hk X V _ _ _ _ D h₃ hD
  have hGap : gap ≤ 1 - entangledValue (compact D h₃) := by
    rwa [compact_value_eq]
  have hδ : 0 < 1 - entangledValue (compact D h₃) := hg.trans_le hGap
  have hδ₁ : 1 - entangledValue (compact D h₃) ≤ 1 :=
    sub_le_self _ (entangledValue_nonneg _)
  have hRep := hrep (compact D h₃) ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ hδ k (hpos.trans_le hk)
  rw [← Nat.cast_mul, answer_card, Nat.cast_ofNat] at hRep
  have hRateLe : rate ≤ c * ((1 - entangledValue (compact D h₃))^13 /
      ((1 - entangledValue (compact D h₃)) + Real.log 8)) :=
    mul_le_mul_of_nonneg_left (gap_absorbs_alphabet _ _ 8 8 hg hGap hδ₁
      (by norm_num) le_rfl) hc.le
  rw [repeatedCompact_value_eq]
  exact hRep.trans (H k hk _ hRateLe)


end HaltingLCS.NativeRevisionRepetitionCore

#print axioms HaltingLCS.NativeRevisionRepetitionCore.exp_threshold
#print axioms HaltingLCS.NativeRevisionRepetitionCore.all_large_repetitions_below_of_exponential
