module

public import Papers.LowTotalDegree.MeasurableSignGrouping
public import Papers.LowTotalDegree.Constants
import Mathlib.Tactic

/-!
# Measurable scoring and the joint measurement theorem

Finite exact moment quadrature can also match the scores of a sufficiently fine finite net
of fixed-size POVMs. Compactness then turns the uniform score approximation into a measurement
attaining the exact claimed bound.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.ObservableLaw

open Finset Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

universe u v

variable {d : Type u} {α : Type v} [Fintype d] [DecidableEq d] [MeasurableSpace α]
local notation "M" => Matrix d d ℂ
local notation "Icap" => ScoreLabel d

/-- Sum of the pointwise best-sign correlations of a list of effects. -/
noncomputable def sampleScore {K : Type*} [Fintype K] (F : K → M) (B : M) : ℝ :=
  ∑ s, absScore (F s) B

omit [DecidableEq d] in
private lemma continuous_sampleScore {K : Type*} [Fintype K] :
    Continuous (fun p : (K → M) × M => sampleScore p.1 p.2) := by
  unfold sampleScore absScore Setup.tauR
  fun_prop

/-- The best-sign correlation of a fixed-length measurement under a measurable law. -/
noncomputable def integratedScore (L : ObservableLaw d α) (μ : Measure α) (F : Icap → M) : ℝ :=
  ∫ i, sampleScore F (L.B i) ∂μ

private lemma sampleScore_integrable (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] (F : Icap → M) :
    Integrable (fun i => sampleScore F (L.B i)) μ :=
  integrable_finsetSum _ fun j _ => L.integrable_continuous μ (continuous_absScore (F j))

private lemma sampleScore_uniform {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ F G : Icap → M, EffectPOVM F → EffectPOVM G → dist F G < δ →
      ∀ B ∈ (involutionSet : Set M), |sampleScore F B - sampleScore G B| ≤ a := by
  let K := {F : Icap → M | EffectPOVM F}
  have hc : IsCompact (K ×ˢ (involutionSet : Set M)) :=
    isCompact_effectPOVM.prod isCompact_involutionSet
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous continuous_sampleScore.continuousOn) a ha
  refine ⟨δ, hδ, fun F G hF hG hFG B hB => ?_⟩
  have hd : dist (F, B) (G, B) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hFG, hδ⟩
  exact (h _ ⟨hF, hB⟩ _ ⟨hG, hB⟩ hd).le

private lemma integratedScore_close (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] (F G : Icap → M) {a : ℝ}
    (h : ∀ B ∈ (involutionSet : Set M), |sampleScore F B - sampleScore G B| ≤ a) :
    |L.integratedScore μ F - L.integratedScore μ G| ≤ a := by
  unfold integratedScore
  rw [← integral_sub (L.sampleScore_integrable μ F) (L.sampleScore_integrable μ G)]
  rw [← Real.norm_eq_abs]
  have he : ∀ᵐ i ∂μ, ‖sampleScore F (L.B i) - sampleScore G (L.B i)‖ ≤ a :=
    ae_of_all _ fun i => by rw [Real.norm_eq_abs]; exact h _ (L.mem_involutions i)
  simpa [Measure.real] using norm_integral_le_of_norm_le_const he

/-- The integrated objective is continuous on the compact POVM space. -/
theorem continuousOn_integratedScore (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ContinuousOn (L.integratedScore μ) {F : Icap → M | EffectPOVM F} := by
  apply (Metric.continuousOn_iff (f := L.integratedScore μ)
    (s := {F : Icap → M | EffectPOVM F})).mpr
  intro F hF e he
  obtain ⟨δ, hδ, hscore⟩ := sampleScore_uniform (d := d) (half_pos he)
  refine ⟨δ, hδ, fun G hG hGF => ?_⟩
  exact (L.integratedScore_close μ G F (hscore G F hG hF hGF)).trans_lt (half_lt_self he)

/-- The best integrated score over capped POVMs is attained. -/
theorem exists_best_integratedScore (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ∃ F : Icap → M, EffectPOVM F ∧
      ∀ G : Icap → M, EffectPOVM G → L.integratedScore μ G ≤ L.integratedScore μ F := by
  let _ : Nonempty Icap := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  obtain ⟨F, hF, hmax⟩ := (isCompact_effectPOVM (d := d) (J := Icap)).exists_isMaxOn
    effectPOVM_nonempty (L.continuousOn_integratedScore μ)
  exact ⟨F, hF, fun G hG => hmax hG⟩

/-- Best-sign value of a capped effect list under a finite law. -/
noncomputable def finiteScore {ι : Type*} [Fintype ι] (S : Setup d ι)
    (F : Icap → M) : ℝ := ∑ i, S.ν i * sampleScore F (S.B i)

private lemma finiteScore_close {ι : Type*} [Fintype ι] (S : Setup d ι) (F G : Icap → M)
    {a : ℝ} (h : ∀ B ∈ (involutionSet : Set M), |sampleScore F B - sampleScore G B| ≤ a) :
    |finiteScore S F - finiteScore S G| ≤ a := by
  unfold finiteScore
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ i, S.ν i * |sampleScore F (S.B i) - sampleScore G (S.B i)| := by
      simp only [← mul_sub, abs_mul, abs_of_nonneg (S.ν_nonneg _)]
    _ ≤ ∑ i, S.ν i * a := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (h _ ⟨S.B_herm i, S.B_sq i⟩) (S.ν_nonneg i)
    _ = a := by rw [← Finset.sum_mul, S.ν_sum, one_mul]

/-- Finite exact moment quadrature uniformly approximates the integrated score over all capped
POVMs. Matching only finitely many scalar observations of the score suffices. -/
theorem exists_uniform_score_quadrature (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    ∃ (ι : Type u) (_ : Fintype ι) (S : Setup d ι),
      L.moment μ = ∑ i, (S.ν i : ℂ) • ChoiMap.atomChoi (S.B i) ∧
      ∀ F : Icap → M, EffectPOVM F → |L.integratedScore μ F - finiteScore S F| ≤ a := by
  classical
  obtain ⟨δ, hδ, hscore⟩ := sampleScore_uniform (d := d) (half_pos ha)
  obtain ⟨net, hnet, hfinite, hcover⟩ :=
    (isCompact_effectPOVM (d := d) (J := Icap)).finite_cover_balls hδ
  let _ : Finite net := hfinite.to_subtype
  let T : net × Icap → M := fun f => f.1.val f.2
  obtain ⟨ι, _, S, hm, hmatch⟩ := L.exists_quadrature_setup μ T
  refine ⟨ι, ‹Fintype ι›, S, hm, ?_⟩
  intro F hF
  obtain ⟨G, hG⟩ := Set.mem_iUnion.mp (hcover hF)
  obtain ⟨hGnet, hFG⟩ := Set.mem_iUnion.mp hG
  have hclose := hscore F G hF (hnet hGnet) (Metric.mem_ball.mp hFG)
  have hGscore : L.integratedScore μ G = finiteScore S G := by
    calc
      _ = ∑ s : Icap, ∫ i, absScore (G s) (L.B i) ∂μ :=
        integral_finsetSum _ fun s _ => L.integrable_continuous μ (continuous_absScore (G s))
      _ = ∑ s : Icap, ∑ i, S.ν i * absScore (G s) (S.B i) :=
        sum_congr rfl (fun s _ => hmatch (⟨G, hGnet⟩, s))
      _ = _ := by
        simp only [finiteScore, sampleScore, Finset.mul_sum]
        exact Finset.sum_comm
  have h₁ := L.integratedScore_close μ F G hclose
  have h₂ := finiteScore_close S F G hclose
  rw [hGscore] at h₁
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2],
    by linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]⟩

/-- A pointwise optimal sign, with true the positive sign. -/
noncomputable def bestSign (F B : M) : Bool := if 0 ≤ Setup.tauR (F * B) then true else false

omit [DecidableEq d] in
lemma sgn_bestSign (F B : M) :
    sgn (bestSign F B) * Setup.tauR (F * B) = absScore F B := by
  unfold bestSign absScore
  by_cases h : 0 ≤ Setup.tauR (F * B)
  · simp [h, sgn, abs_of_nonneg h]
  · simp [h, sgn, abs_of_neg (lt_of_not_ge h)]

/-- Optimal signs are measurable even on an arbitrary measurable sample space. -/
theorem measurable_bestSign (L : ObservableLaw d α) (F : M) :
    Measurable (fun i => bestSign F (L.B i)) := by
  have hc : Continuous (fun B => Setup.tauR (F * B)) := by
    unfold Setup.tauR
    fun_prop
  have h : MeasurableSet {i | 0 ≤ Setup.tauR (F * L.B i)} :=
    measurableSet_le measurable_const (hc.measurable.comp L.measurable_B)
  exact Measurable.ite h measurable_const measurable_const

lemma integratedScore_eq_signs (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] (F : Icap → M) :
    L.integratedScore μ F =
      ∑ j, ∫ i, sgn (bestSign (F j) (L.B i)) * Setup.tauR (F j * L.B i) ∂μ := by
  simp only [integratedScore, sampleScore, sgn_bestSign]
  exact integral_finsetSum _ fun j _ => L.integrable_continuous μ (continuous_absScore (F j))

/-- The joint-measurement bound for arbitrary measurable laws, in terms of the integrated
absolute score. The zero-deficit case also follows by compact attainment. -/
theorem exists_score_ge_bound [Nonempty d] (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε ζ : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε ζ) :
    ∃ F : Icap → M, EffectPOVM F ∧
      1 - L.integratedScore μ F ≤ 2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) := by
  classical
  obtain ⟨F, hF, hBest⟩ := L.exists_best_integratedScore μ
  refine ⟨F, hF, ?_⟩
  let C : ℝ := 2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ)
  change 1 - L.integratedScore μ F ≤ C
  by_contra! h
  let a := (1 - L.integratedScore μ F - C) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨ι, _, S, hm, happrox⟩ := L.exists_uniform_score_quadrature μ ha
  obtain ⟨G, hG, hGscore⟩ := S.exists_padded_score (S.main_finite hA (L.rob_match μ S hm hR))
  have hs : 1 - finiteScore S G ≤ C := by
    simpa only [finiteScore, sampleScore, Finset.mul_sum, absScore,
      Finset.sum_comm (s := (Finset.univ : Finset ι)), C] using hGscore
  have haG := (abs_le.mp (happrox G hG)).1
  have hBestG := hBest G hG
  dsimp only [a] at haG
  linarith

/-- The joint-measurement bound with a fixed cap on the number of measurable signs. -/
theorem main_measurable_padded [Nonempty d] (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε ζ : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε ζ) :
    ∃ (F : Icap → M) (sign : Icap → α → Bool), EffectPOVM F ∧
      (∀ j, Measurable (sign j)) ∧
      1 - (∑ j, ∫ i, sgn (sign j i) * Setup.tauR (F j * L.B i) ∂μ) ≤
        2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) := by
  obtain ⟨F, hF, hscore⟩ := L.exists_score_ge_bound μ hA hR
  refine ⟨F, fun j i => bestSign (F j) (L.B i), hF, fun j => L.measurable_bestSign (F j), ?_⟩
  rwa [← L.integratedScore_eq_signs μ F]

/-- The arbitrary measurable-law joint-measurement theorem. The outcomes are a finite set
of distinct measurable sign strings, of cardinality at most the source's cap. -/
theorem main_measurable [Nonempty d] (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε ζ : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε ζ) :
    ∃ (t : Finset (α → Bool)) (G : t → M),
      t.card ≤ Fintype.card d ^ 2 + 1 ∧ (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
        1 - (∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * L.B i) ∂μ) ≤
          2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ) := by
  obtain ⟨F, hF, hscore⟩ := L.exists_score_ge_bound μ hA hR
  obtain ⟨t, G, ht, hs, hG, hEq⟩ := effectPOVM_group_signs F hF
    (fun j i => bestSign (F j) (L.B i)) (fun j => L.measurable_bestSign (F j)) L.B μ (by
      intro j
      simp only [sgn_bestSign]
      exact L.integrable_continuous μ (continuous_absScore (F j)))
  exact ⟨t, G, ht.trans_eq (Fintype.card_fin _), hs, hG,
    by rwa [hEq, ← L.integratedScore_eq_signs μ F]⟩

/-- The numerical small-error corollary of the measurable joint-measurement theorem. -/
theorem main_measurable_of_small [Nonempty d] (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε ζ c : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε ζ)
    (hc : 0 ≤ c) (hε : ε ≤ kappa A * c ^ 8) (hζ : ζ ≤ kappa A * c ^ 2) :
    ∃ (t : Finset (α → Bool)) (G : t → M),
      t.card ≤ Fintype.card d ^ 2 + 1 ∧ (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
        1 - (∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * L.B i) ∂μ) ≤ c := by
  classical
  obtain ⟨I, _, S, hm, -⟩ := L.exists_quadrature_setup μ (fun _ : Unit => (0 : M))
  have hSR := L.rob_match μ S hm hR
  have hbound := deficit_le_of_small hA hc (S.comm_error_nonneg hSR.comm)
    (Setup.Rob.slack_nonneg S hSR) hε hζ
  obtain ⟨t, G, ht, hs, hG, hscore⟩ := L.main_measurable μ hA hR
  exact ⟨t, G, ht, hs, hG, hscore.trans hbound⟩

end Papers.LowTotalDegree.Joint.ObservableLaw
