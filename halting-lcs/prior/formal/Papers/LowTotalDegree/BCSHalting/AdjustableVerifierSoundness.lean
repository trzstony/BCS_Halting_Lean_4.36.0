module

public import Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness
public import Papers.LowTotalDegree.BCSHalting.ConcreteVerifierPerfect

/-! Section 9's adjustable-soundness verifier uses the very same three
question laws and changes only their rational mixing weights. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSoundness

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open ReweightedVerifierSoundness ConcreteComparisonVerifier ComparisonAdjustableGap AffineGameReuse

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype X] [Fintype Y] {b k : ℕ}

/-- The manuscript's weights: comparison has mass (1-alpha); each local
branch has mass (alpha/2). -/
noncomputable def samplerAt (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :=
  mix (ConcreteComparisonVerifier.sampler (F := F) D hb) (LocalVerifierSampler.leftSampler D)
    (LocalVerifierSampler.rightSampler D hk) (1 - (α : ℝ)) ((α : ℝ) / 2) ((α : ℝ) / 2)
    (sub_nonneg.mpr (by exact_mod_cast hα₁.le))
    (div_nonneg (by exact_mod_cast hα.le) (by norm_num))
    (div_nonneg (by exact_mod_cast hα.le) (by norm_num))
    (by ring)

noncomputable abbrev verifier (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) :
    Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool :=
  game (samplerAt D hb hk α hα hα₁)

theorem winProbability_eq (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1)
    (S : Strategy (verifier (F := F) D hb hk α hα hα₁)) :
    S.winProbability = (1 - (α : ℝ)) * comparisonScore D hb S +
      (α : ℝ) / 2 * score (LocalVerifierSampler.leftSampler D) S +
      (α : ℝ) / 2 * score (LocalVerifierSampler.rightSampler D hk) S := by
  have h := ThreeVariableVerifierCore.score_eq (samplerAt D hb hk α hα hα₁) S
  exact h.trans (score_mix S (ConcreteComparisonVerifier.sampler D hb)
    (LocalVerifierSampler.leftSampler D) (LocalVerifierSampler.rightSampler D hk)
    (1 - (α : ℝ)) ((α : ℝ) / 2) ((α : ℝ) / 2) _ _ _ _)

/-- The rational parameters certified by the scalar comparison proof. -/
def ParameterBound (α cap : ℚ) (target : ℝ) : Prop :=
  ∀ c l₀ l₁ τ : ℝ, l₀ ≤ 1 → l₁ ≤ 1 → τ ≤ Real.sqrt (cap : ℝ) →
    poly (2*c-1) ≤ 1920*τ →
    (1 - (α : ℝ))*c + (α : ℝ)/2*l₀ + (α : ℝ)/2*l₁ < target

theorem winProbability_lt (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α cap : ℚ) (hα : 0 < α) (hα₁ : α < 1) {target : ℝ}
    (hpar : ParameterBound α cap target)
    (hg : entangledValue (asGame D hb) ≤ (cap : ℝ))
    (S : Strategy (verifier (F := F) D hb hk α hα hα₁)) :
    S.winProbability < target := by
  obtain ⟨T, hT, hlegal, hST⟩ := ThreeVariableVerifierCore.exists_legal_projective S rfl
  refine hST.trans_lt ?_
  rw [winProbability_eq D hb hk α hα hα₁ T]
  exact hpar _ _ _ _ (score_le_one _ T) (score_le_one _ T) (Real.sqrt_le_sqrt hg)
    (legal_comparison_bounds D hb T hT hlegal).2

/-- The supremum is bounded by the target even without any attainment
assumption about no-case strategies. -/
theorem value_le (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α cap : ℚ) (hα : 0 < α) (hα₁ : α < 1) {target : ℝ} (ht : 0 ≤ target)
    (hpar : ParameterBound α cap target) (hg : entangledValue (asGame D hb) ≤ (cap : ℝ)) :
    entangledValue (verifier (F := F) D hb hk α hα hα₁) ≤ target := by
  unfold entangledValue
  by_cases hn : (Set.range (Strategy.winProbability
      (G := verifier (F := F) D hb hk α hα hα₁))).Nonempty
  · apply csSup_le hn
    rintro _ ⟨S, rfl⟩
    exact (winProbability_lt D hb hk α cap hα hα₁ hpar hg S).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact ht

theorem exists_perfect (D : Data X Y k) (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (α : ℚ) (hα : 0 < α) (hα₁ : α < 1) {m : ℕ} (hm : 0 < m)
    (P : ConcreteVerifierPerfect.AffineProjectors D m) :
    ∃ S : Strategy (verifier (F := F) D hb hk α hα hα₁), S.winProbability = 1 :=
  ConcreteVerifierPerfect.exists_perfect hb hk hm P (1 - (α : ℝ)) ((α : ℝ) / 2) ((α : ℝ) / 2)
    _ _ _ _

theorem exists_parameters (target : ℝ) (h : threshold < target) (h₁ : target < 1) :
    ∃ p' α cap : ℚ, threshold < (p' : ℝ) ∧ 0 < α ∧ α < 1 ∧ 0 < cap ∧
      ParameterBound α cap target :=
  exists_rational_parameters target h h₁

end Papers.LowTotalDegree.BCSHalting.AdjustableVerifierSoundness
