module

public import Papers.LowTotalDegree.BCSHalting.CVYBitSamplerLaws
import Mathlib.Tactic

/-! Conditional real expectations for the nested PMF of Lemma cvy:bits.
The eight conditional experiments and their weights are derived by expanding
the checked sampler, not stipulated as a second sampling model. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.CVY

open Finset
open scoped BigOperators

noncomputable def bitRealExpect {α : Type} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

theorem bitRealExpect_bind {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    bitRealExpect (p.bind q) f = bitRealExpect p (fun a => bitRealExpect (q a) f) := by
  have h (b : β) : ((p.bind q) b).toReal = ∑ a, (p a).toReal * (q a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)
  simp only [bitRealExpect, h, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum]

theorem bitRealExpect_pure {α : Type} [Fintype α] (a : α) (f : α → ℝ) :
    bitRealExpect (PMF.pure a) f = f a := by
  classical
  unfold bitRealExpect
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · exact fun h => (h (mem_univ _)).elim

theorem bitRealExpect_map {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    bitRealExpect (p.map g) f = bitRealExpect p (f ∘ g) := by
  rw [PMF.map, bitRealExpect_bind]
  simp only [Function.comp_apply, bitRealExpect_pure]
  rfl

theorem bitRealExpect_uniform {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    bitRealExpect (bitUniform α) f = 𝔼 a : α, f a := by
  simp only [bitRealExpect, bitUniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem bitBoolAverage (f : Bool → ℝ) :
    (𝔼 b : Bool, f b) = (f true + f false) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  rfl

theorem bitRealExpect_fair {α : Type} [Fintype α] (p : Bool → PMF α) (f : α → ℝ) :
    bitRealExpect ((bitUniform Bool).bind p) f =
      (bitRealExpect (p true) f + bitRealExpect (p false) f) / 2 := by
  rw [bitRealExpect_bind, bitRealExpect_uniform, Fintype.expect_eq_sum_div_card, Fintype.sum_bool,
    Fintype.card_bool]
  rfl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m s : ℕ}

theorem bitRealExpect_outerLaw (hk : 0 < k) (hm : 0 < m) (f : OuterQuestion F k m → ℝ) :
    bitRealExpect (outerLaw hk hm) f =
      ((𝔼 l : LocalVerifierSampler.Line F m, f (.inl l)) +
        (𝔼 i : Fin k, 𝔼 v : Point F m, f (.inr (i, v)))) / 2 := by
  rw [outerLaw, bitRealExpect_fair]
  simp [bitRealExpect_bind, bitRealExpect_map, bitRealExpect_uniform, Function.comp_def]

theorem bitRealExpect_probeOrdinary (l : LocalVerifierSampler.Line F m) (f : F → ℝ) :
    bitRealExpect (probeParameterLaw (k := k) (.inl l)) f = 𝔼 t : F, f t :=
  bitRealExpect_uniform f

theorem bitRealExpect_probePointed (i : Fin k) (v : Point F m) (f : F → ℝ) :
    bitRealExpect (probeParameterLaw (.inr (i, v))) f =
      (f 0 + (𝔼 t : NonzeroParameter F, f t.val)) / 2 := by
  rw [probeParameterLaw, bitRealExpect_fair]
  simp [bitRealExpect_map, bitRealExpect_pure, bitRealExpect_uniform, Function.comp_def]

noncomputable def cvyInnerAverage (f : BitDraw F k m s → ℝ) (j : OuterQuestion F k m) : ℝ :=
  𝔼 l : LocalVerifierSampler.Line F s, 𝔼 u : F, f (.inl (j, l, u))

noncomputable def cvyHiddenAverage (f : BitDraw F k m s → ℝ) (j : OuterQuestion F k m)
    (t : F) : ℝ :=
  𝔼 z : Point F s, 𝔼 u : NonzeroParameter F, f (.inr ((j, t, z), some u))

noncomputable def cvyDirectAverage (f : BitDraw F k m s → ℝ) (j : OuterQuestion F k m)
    (t : F) : ℝ :=
  𝔼 z : Point F s, f (.inr ((j, t, z), none))

/-- Average of the exact hidden-test and direct-test alternatives at a fixed
outer label and parameter. -/
noncomputable def cvyProbeAverage (f : BitDraw F k m s → ℝ) (j : OuterQuestion F k m)
    (t : F) : ℝ := (cvyHiddenAverage f j t + cvyDirectAverage f j t) / 2

/-- Sampler expectation expanded into its ordinary and pointed conditional
experiments, including the punctured pointed branch and the zero anchor. -/
theorem bitRealExpect_drawLaw (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    (f : BitDraw F k m s → ℝ) :
    bitRealExpect (bitDrawLaw hk hm hs) f =
      ((𝔼 l : LocalVerifierSampler.Line F m,
          (cvyInnerAverage f (.inl l) + (𝔼 t : F, cvyProbeAverage f (.inl l) t)) / 2) +
        (𝔼 i : Fin k, 𝔼 v : Point F m,
          (cvyInnerAverage f (.inr (i, v)) +
            (cvyProbeAverage f (.inr (i, v)) 0 +
              (𝔼 t : NonzeroParameter F, cvyProbeAverage f (.inr (i, v)) t.val)) / 2) / 2)) /
        2 := by
  have hprobe (j : OuterQuestion F k m) (t : F) :
      (𝔼 z : Point F s,
          ((𝔼 u : NonzeroParameter F, f (.inr ((j, t, z), some u))) +
            f (.inr ((j, t, z), none))) / 2) = cvyProbeAverage f j t := by
    unfold cvyProbeAverage cvyHiddenAverage cvyDirectAverage
    simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib]
  rw [bitDrawLaw, bitRealExpect_bind, bitRealExpect_outerLaw]
  simp only [bitRealExpect_map, bitRealExpect_bind, bitRealExpect_uniform, bitRealExpect_pure,
    bitBoolAverage, ite_true, ite_false, Bool.false_eq_true, Function.comp_apply, hprobe,
    bitRealExpect_probeOrdinary, bitRealExpect_probePointed, cvyInnerAverage]

end Papers.LowTotalDegree.BCSHalting.CVY
