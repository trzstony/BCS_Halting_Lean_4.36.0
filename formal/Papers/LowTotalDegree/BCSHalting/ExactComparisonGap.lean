module

public import Papers.LowTotalDegree.BCSHalting.FixedWireLink
import Mathlib.Tactic

/-! Export the sharper decimal upper bound used in the manuscript's
calculation, for the exact production verifier and identical wire weights. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ExactComparisonGap

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open ReweightedVerifierSoundness AffineGameReuse ConcreteComparisonVerifier
open scoped BigOperators

theorem comparison_lt (c τ : ℝ) (hτ : τ ≤ 1 / 1000)
    (hq : 2455 * (2 * c - 1) ^ 2 + 3267 * (2 * c - 1) - 4378 ≤ 1920 * τ) :
    c < 9135 / 10000 := by
  by_contra! hc
  have hp := mul_nonneg (show 0 ≤ c - 9135 / 10000 by linarith)
    (show 0 ≤ (2 * c - 1) + 827 / 1000 by linarith)
  nlinarith only [hp, hq, hτ, hc]

theorem weight_score_lt (c l₀ l₁ τ : ℝ) (h₀ : l₀ ≤ 1) (h₁ : l₁ ≤ 1)
    (hτ : τ ≤ 1 / 1000)
    (hq : 2455 * (2 * c - 1) ^ 2 + 3267 * (2 * c - 1) - 4378 ≤ 1920 * τ) :
    (199 / 200) * c + (1 / 400) * l₀ + (1 / 400) * l₁ < 9139325 / 10000000 := by
  linarith only [comparison_lt c τ hτ hq, h₀, h₁]

variable {F X Y J K : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] [Fintype J] [Fintype K] {b k : ℕ}

theorem revised_value_le_exact (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (L : Sampler J (Variable (F := F) D)) (R : Sampler K (Variable (F := F) D))
    (hg : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (ThreeVariableVerifierCore.game (revised D hb L R)) ≤ 9139325 / 10000000 := by
  unfold entangledValue
  by_cases hn : (Set.range (Strategy.winProbability
      (G := ThreeVariableVerifierCore.game (revised D hb L R)))).Nonempty
  · apply csSup_le hn
    rintro _ ⟨S, rfl⟩
    obtain ⟨T, hT, hlegal, hST⟩ := ThreeVariableVerifierCore.exists_legal_projective S rfl
    apply hST.trans
    have hq := (legal_comparison_bounds D hb T hT hlegal).2
    have hτ : √(entangledValue (asGame D hb)) ≤ 1 / 1000 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num at hg ⊢; exact hg⟩
    have hs : T.winProbability =
        (199 / 200) * comparisonScore D hb T + (1 / 400) * score L T + (1 / 400) * score R T := by
      rw [ThreeVariableVerifierCore.score_eq]
      exact score_mix T (sampler D hb) L R (199 / 200) (1 / 400) (1 / 400)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hs]
    exact (weight_score_lt _ _ _ _ (score_le_one L T) (score_le_one R T) hτ hq).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num

omit [Fintype J] [Fintype K] in
theorem mainTex_value_le_exact [CharP F 2] (D : Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (hg : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (mainTexVerifier (F := F) D hb hk) ≤ 9139325 / 10000000 :=
  revised_value_le_exact D hb _ _ hg

section Wire

open FixedWireLink BaseToRevisedVerifier RationalComparisonRows
open RepetitionGapArithmetic

variable {V : Type} [Fintype V] [LinearOrder V] [Nonempty X]
  [Encodable X] [Encodable V] [CharP F 2] {q : ℕ}

set_option synthInstance.maxSize 1000 in
-- The wire uses the same typed outcomes and the same proof-relevant repetition count.
omit [Encodable X] [Encodable V] in
theorem fixed_wire_value_le_exact (e : F ≃ Fin q) (T : TraceTable F) (D : BaseGame.Layout X V)
    (C g : ℚ) (hC : 0 < C) (hg : 0 < g)
    (hR : entangledValue (asGame (FixedWireLink.repeated D C g) (repeatedWidth D)) ≤ 1 / 1000000) :
    entangledValue (representedGame e T D C g hC hg) ≤ 9139325 / 10000000 := by
  rw [FixedWireLink.value_eq e T D C g hC hg]
  exact mainTex_value_le_exact _ (repeatedWidth D) (copyCount_pos C g hC hg) hR

end Wire

set_option synthInstance.maxSize 1000 in
/-- One rational coefficient suffices uniformly for all base inputs to the
same production wire constructor. This does not change the emitted masses. -/
theorem exists_uniform_fixed_wire_bound :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧
    ∀ {F X V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
      [CharP F 2] [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
      [Encodable X] [Encodable V] {q : ℕ},
      ∀ (e : F ≃ Fin q) (T : RationalComparisonRows.TraceTable F) (D : BaseGame.Layout X V)
        (g : ℚ) (hg : 0 < g),
      (g : ℝ) ≤ 1 - entangledValue (BaseGame.game D) →
      entangledValue (FixedWireLink.representedGame e T D C g hC hg) ≤ 9139325 / 10000000 := by
  obtain ⟨C, hC, hhalf, hs⟩ := RepetitionIntegration.exists_uniform_count_sound
  refine ⟨C, by exact_mod_cast hC, hhalf, ?_⟩
  intro F X V _ _ _ _ _ _ _ _ _ _ _ q e T D g hg hgap
  apply fixed_wire_value_le_exact
  rw [BaseToRevisedVerifier.repeated_value_eq]
  refine (hs ⟨fun _ => 0⟩ ⟨fun _ => 0⟩ _ g (by exact_mod_cast hg) ?_).le
  rw [← BaseAffineData.entangledValue_eq D (BaseToRevisedVerifier.baseWidth D)]
  exact hgap

end Papers.LowTotalDegree.BCSHalting.ExactComparisonGap
