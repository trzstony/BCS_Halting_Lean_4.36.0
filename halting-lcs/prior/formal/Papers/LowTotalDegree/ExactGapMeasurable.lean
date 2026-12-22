module

public import Papers.LowTotalDegree.ExactGapScore
public import Papers.LowTotalDegree.MeasurableSourceForms
import Mathlib.Tactic

/-!
# The exact-gap joint measurement for arbitrary measurable laws

Exact finite quadrature preserves the hypotheses and approximates capped POVM scores uniformly.
Compact attainment therefore transfers the sharp finite-law correlation with no loss.
-/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.ObservableLaw

open Matrix MeasureTheory
open scoped ComplexOrder

variable {d α : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [MeasurableSpace α]

local notation "M" => Matrix d d ℂ
local notation "Icap" => ScoreLabel d

/-- At zero slack the best capped integrated score is at least `1 - A ε / 4`. -/
theorem exists_exactGap_integratedScore (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε 0) :
    ∃ F : Icap → M, EffectPOVM F ∧ 1 - A * ε / 4 ≤ L.integratedScore μ F := by
  classical
  obtain ⟨F, hF, hBest⟩ := L.exists_best_integratedScore μ
  refine ⟨F, hF, ?_⟩
  by_contra! hno
  let a := (1 - A * ε / 4 - L.integratedScore μ F) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨ι, _, S, hm, happrox⟩ := L.exists_uniform_score_quadrature μ ha
  obtain ⟨G, hG, hg⟩ := S.exactGap_finite_score hA (L.rob_match μ S hm hR)
  have hclose := (abs_le.mp (happrox G hG)).1
  have hb := hBest G hG
  dsimp only [a] at hclose
  linarith only [hclose, hg, hb, hno]

/-- **Exact gap**, arbitrary sampling law: at zero slack there is a measurement with at most
`D² + 1` distinct measurable sign strings and correlation at least `1 - A ε / 4`. -/
theorem main_exactGap (L : ObservableLaw d α) (μ : Measure α) [IsProbabilityMeasure μ]
    {A ε : ℝ} (hA : 1 ≤ A) (hR : L.Rob μ A ε 0) :
    ∃ (t : Finset (α → Bool)) (G : t → M),
      t.card ≤ Fintype.card d ^ 2 + 1 ∧ (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
        1 - A * ε / 4 ≤ ∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * L.B i) ∂μ := by
  obtain ⟨F, hF, hscore⟩ := L.exists_exactGap_integratedScore μ hA hR
  obtain ⟨t, G, ht, hs, hG, hEq⟩ := effectPOVM_group_signs F hF
    (fun j i => bestSign (F j) (L.B i)) (fun j => L.measurable_bestSign (F j)) L.B μ (by
      intro j
      simp only [sgn_bestSign]
      exact L.integrable_continuous μ (continuous_absScore (F j)))
  exact ⟨t, G, ht.trans_eq (Fintype.card_fin _), hs, hG,
    by rwa [hEq, ← L.integratedScore_eq_signs μ F]⟩

/-- The exact-gap theorem with the source's product-law and generator-energy hypotheses. -/
theorem main_exactGap_of_source (L : ObservableLaw d α) (μ : Measure α)
    [IsProbabilityMeasure μ] {A ε : ℝ} (hA : 1 ≤ A)
    (hcomm : (∫ z : α × α, commCost (L.B z.1) (L.B z.2) ∂μ.prod μ) ≤ ε)
    (hlist : ∀ (k : ℕ) (W : Fin k → M), (∀ a, (W a).IsHermitian) →
      Nat.choose (k + 1) 2 ≤ Fintype.card d ^ 2 → (1 - ∑ a, W a * W a).PosSemidef →
      (∑ a, ((W a)ᴴ * L.generator μ (W a)).trace.re) / Fintype.card d ≤ A * L.lnormL μ W) :
    ∃ (t : Finset (α → Bool)) (G : t → M),
      t.card ≤ Fintype.card d ^ 2 + 1 ∧ (∀ s : t, Measurable s.val) ∧ EffectPOVM G ∧
        1 - A * ε / 4 ≤ ∑ s : t, ∫ i, sgn (s.val i) * Setup.tauR (G s * L.B i) ∂μ :=
  L.main_exactGap μ hA (L.rob_of_source μ hcomm fun k W hW hk hAdm =>
    by simpa only [add_zero] using hlist k W hW hk hAdm)

end Papers.LowTotalDegree.Joint.ObservableLaw
