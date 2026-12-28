import OrderedEmitValue
import NativeRevisionRepetitionCore
import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part08
import Mathlib.Tactic

/-! Sharper, uniform amplification for the December 28 revision.
The same comparison-only verifier and literal occurrence map are used.
The tighter scalar target needs a smaller repeated-game value, not a
different compiler or an additional repetition assumption. -/
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeRevisionTighterGap

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open CompactAffineTransport RepetitionGapArithmetic
open AffineGameReuse ComparisonFiberGame

theorem correlation_lt (u τ : ℝ) (hτ : τ ≤ 1 / 2000)
    (hq : 2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ) :
    u < 8268 / 10000 := by
  by_contra! hu
  have hs := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ u + 8268 / 10000 by linarith)
  nlinarith only [hs, hu, hq, hτ]

/-- The exact comparison-only game (not the older mixed test). -/
theorem value_le_9134 {X Y : Type} [Fintype X] [Fintype Y] {k b : ℕ}
    (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (hbase : entangledValue (asGame D hb) ≤ 1 / 4000000) :
    entangledValue (HaltingLCSBinaryComparison.binaryGame D b) ≤ 9134 / 10000 := by
  unfold entangledValue
  by_cases hn : (Set.range (Strategy.winProbability
      (G := HaltingLCSBinaryComparison.binaryGame D b))).Nonempty
  · apply csSup_le hn
    rintro _ ⟨S, rfl⟩
    obtain ⟨T, hT, hl, hST⟩ :=
      SampledComparisonGame.exists_legal_projective _ _ _ _ _ _ _ S
    have hq := (fiber_legal_comparison D hb (r := (1 : ZMod 2)) (by decide) T hT hl).2
    have hτ : √(entangledValue (asGame D hb)) ≤ 1 / 2000 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num at hbase ⊢; exact hbase⟩
    have hu := correlation_lt _ _ hτ hq
    exact hST.trans (by linarith only [hu])
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

/-- The old rational count's lower bound 28 already suffices for
the tighter target. The proof now preserves the stronger quantifier
over all larger fixed repetition counts as required in the revision. -/
theorem smaller_value_bound (v c C g δ N M : ℝ) (k : ℕ)
    (hc : 0 < C) (hCc : C ≤ c) (hg : 0 < g) (hgδ : g ≤ δ) (hδ : δ ≤ 1)
    (hN : 1 ≤ N) (hNM : N ≤ M)
    (hk : 28 / (C * (g / M)^13) ≤ (k : ℝ))
    (hv : v ≤ Real.exp (-(c * (δ^13 / (δ + Real.log N)) * (k : ℝ)))) :
    v < 1 / 4000000 := by
  have hM : 0 < M := by linarith
  have hcoef : 0 < C * (g / M)^13 := by positivity
  have hk' := (div_le_iff₀ hcoef).mp hk
  have hweak := gap_absorbs_alphabet g δ N M hg hgδ hδ hN hNM
  have hcoef' : C * (g / M)^13 ≤ c * (δ^13 / (δ + Real.log N)) :=
    mul_le_mul hCc hweak (by positivity) (hc.trans_le hCc).le
  have h28 : 28 ≤ c * (δ^13 / (δ + Real.log N)) * (k : ℝ) := by
    rw [mul_comm] at hk'
    exact hk'.trans (mul_le_mul_of_nonneg_right hcoef' (by positivity))
  have hexp : Real.exp (-28) ≤ (1/2 : ℝ)^28 := by
    rw [show (-28 : ℝ) = (28 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le _
  exact (hv.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp)).trans_lt (by norm_num)

/-- Uniform repetition threshold, independent of input.  The answer
alphabet product is exactly eight. -/
theorem all_large_repetitions (gap : ℝ) (hgap : 0 < gap) :
    ∃ k₀ : ℕ, 0 < k₀ ∧
      ∀ k ≥ k₀, ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (h₃ : ∀ x, (D.support x).card = 3),
        gap ≤ 1 - entangledValue (BaseGame.game D) →
        entangledValue (repeatedCompact D h₃ k) ≤ 1 / 4000000 := by
  exact NativeRevisionRepetitionCore.all_large_repetitions_below_of_exponential
    distributionUniformExponential gap (1 / 4000000) hgap (by norm_num)

theorem all_large_comparison (gap : ℝ) (hg : 0 < gap) :
    ∃ k₀ : ℕ, 0 < k₀ ∧
      ∀ k ≥ k₀, ∀ {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
        (D : BaseGame.Layout X V) (_h₃ : ∀ x, (D.support x).card = 3),
        gap ≤ 1 - entangledValue (BaseGame.game D) →
        entangledValue (amplifiedGame D k) ≤ 9134 / 10000 := by
  obtain ⟨k₀,hk₀,H⟩ := all_large_repetitions gap hg
  refine ⟨k₀,hk₀,?_⟩
  intro k hk X V _ _ _ _ D h₃ h
  exact value_le_9134 _ (repeated_width_le D h₃) (H k hk D h₃ h)

open OrderedEmitValue ExplicitCompiler SortedBaseRows ConcreteBaseLayout

theorem all_large_literal_comparison (gap : ℝ) (hg : 0 < gap) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      ∀ (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]
        (hfit : Fits rows B) (hsort : Sorted rows),
        gap ≤ 1 - entangledValue (BaseGame.game (layout rows B hfit hsort)) →
        entangledValue (emittedGame rows B hfit hsort k) ≤ 9134 / 10000 := by
  obtain ⟨k₀,hk₀,H⟩ := all_large_comparison gap hg
  refine ⟨k₀,hk₀,?_⟩
  intro k hk rows B _ hfit hsort h
  rw [emittedGame_value_eq]
  exact H k hk (layout rows B hfit hsort) (layout_width rows B hfit hsort) h

end HaltingLCS.NativeRevisionTighterGap

#print axioms HaltingLCS.NativeRevisionTighterGap.value_le_9134
#print axioms HaltingLCS.NativeRevisionTighterGap.all_large_repetitions
#print axioms HaltingLCS.NativeRevisionTighterGap.all_large_literal_comparison
