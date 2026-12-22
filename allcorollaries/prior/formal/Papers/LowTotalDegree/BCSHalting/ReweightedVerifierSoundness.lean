module

public import Papers.LowTotalDegree.BCSHalting.ConcreteComparisonSoundness
public import Papers.LowTotalDegree.BCSHalting.ComparisonAdjustableGap
public import Papers.LowTotalDegree.BCSHalting.ConcreteLocalVerifier

/-! Mix local tests with the concrete comparison law without leaking the branch. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness

open QuantumParallelRepetition ThreeVariableVerifierCore SampledComparisonGame
open scoped BigOperators

variable {I J K V : Type} [Fintype I] [Fintype J] [Fintype K]

def mix (C : Sampler I V) (L : Sampler J V) (R : Sampler K V)
    (c l r : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ l) (hr : 0 ≤ r) (h : c + l + r = 1) :
    Sampler (I ⊕ J ⊕ K) V where
  mass := Sum.elim (fun i => c * C.mass i)
    (Sum.elim (fun j => l * L.mass j) (fun k => r * R.mass k))
  nonneg := by
    rintro (i | j | k)
    · exact mul_nonneg hc (C.nonneg i)
    · exact mul_nonneg hl (L.nonneg j)
    · exact mul_nonneg hr (R.nonneg k)
  normalized := by
    simp [Fintype.sum_sum_type, ← Finset.mul_sum, C.normalized, L.normalized, R.normalized,
      ← add_assoc, h]
  row := Sum.elim C.row (Sum.elim L.row R.row)
  slot := Sum.elim C.slot (Sum.elim L.slot R.slot)
  distinct := by
    rintro (i | j | k)
    · exact C.distinct i
    · exact L.distinct j
    · exact R.distinct k

variable [Fintype V]

noncomputable def score {G : Game (Equation V) V Answer Bool}
    {A : Type} [Fintype A] (M : Sampler A V) (S : Strategy G) : ℝ :=
  ∑ i, M.mass i * pairScore S (M.row i) ((M.row i).1 (M.slot i))

theorem score_le_one {G : Game (Equation V) V Answer Bool}
    {A : Type} [Fintype A] (M : Sampler A V) (S : Strategy G) : score M S ≤ 1 := by
  unfold score
  rw [← M.normalized]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pairScore_le_one S _ _) (M.nonneg i)

theorem score_mix {G : Game (Equation V) V Answer Bool} (S : Strategy G)
    (C : Sampler I V) (L : Sampler J V) (R : Sampler K V)
    (c l r : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ l) (hr : 0 ≤ r) (h : c + l + r = 1) :
    score (mix C L R c l r hc hl hr h) S = c * score C S + l * score L S + r * score R S := by
  simp only [score, Fintype.sum_sum_type, mix, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← Finset.mul_sum, add_assoc]

variable {F X Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype X] [Fintype Y] {b k : ℕ}

open ConcreteComparisonVerifier AffineGameReuse

noncomputable def revised (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (L : Sampler J (Variable (F := F) D)) (R : Sampler K (Variable (F := F) D)) :=
  mix (sampler D hb) L R (199 / 200) (1 / 400) (1 / 400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Local branch details do not affect the no-case calculation.
No assumption is made about the incoming POVMs or state. -/
theorem revised_value_le (D : Data X Y k) (hb : ∀ x, D.width x ≤ b)
    (L : Sampler J (Variable (F := F) D)) (R : Sampler K (Variable (F := F) D))
    (hg : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (ThreeVariableVerifierCore.game (revised D hb L R)) ≤ 914 / 1000 := by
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
    exact (ComparisonGapScalars.revised_gap _ _ _ _ (score_le_one L T) (score_le_one R T)
      hτ hq).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    norm_num


/-- The actual manuscript verifier with both local samplers. -/
noncomputable def mainTexVerifier [CharP F 2] (D : Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k) :
    Game (Equation (Variable (F := F) D)) (Variable (F := F) D) Answer Bool :=
  ThreeVariableVerifierCore.game (revised D hb
    (LocalVerifierSampler.leftSampler (F := F) D) (LocalVerifierSampler.rightSampler D hk))

theorem mainTexVerifier_value_le [CharP F 2] (D : Data X Y k)
    (hb : ∀ x, D.width x ≤ b) (hk : 0 < k)
    (hg : entangledValue (asGame D hb) ≤ 1 / 1000000) :
    entangledValue (mainTexVerifier (F := F) D hb hk) ≤ 914 / 1000 :=
  revised_value_le D hb _ _ hg

end Papers.LowTotalDegree.BCSHalting.ReweightedVerifierSoundness
