module
public import Papers.LowTotalDegree.BCSHalting.WeightedCoareaEnergy
public import Papers.LowTotalDegree.BCSHalting.WeightedCutGlobal
import Mathlib.Tactic

/-! Select a genuine scalar threshold and verify the replacement cut
with the exact constants of §6. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.WeightedCutReplacement
open MeasureTheory Set
open scoped BigOperators
open WeightedCutBoundary WeightedCoarea WeightedCoareaEnergy
variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem exists_interval_le_average (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Icc a b)) (C : ℝ)
    (h : (∫ t in Icc a b, f t) ≤ (b - a) * C) :
    ∃ t ∈ Icc a b, f t ≤ C := by
  by_contra! H
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (ne_of_lt measure_Icc_lt_top)
  have ha : ∀ᵐ t ∂ν, t ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hp : 0 ≤ᵐ[ν] fun t => f t - C := ha.mono fun t ht => sub_nonneg.mpr (H t ht).le
  have hi : Integrable (fun t => f t - C) ν := hf.sub (integrable_const C)
  have hsupport : Icc a b ⊆ Function.support (fun t => f t - C) :=
    fun t ht => sub_ne_zero.mpr (H t ht).ne'
  have hvol : 0 < ν (Icc a b) := by
    rw [show ν = volume.restrict (Icc a b) from rfl,
      Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hpos := (integral_pos_iff_support_of_nonneg_ae hp hi).mpr
    (hvol.trans_le (measure_mono hsupport))
  have hc : ν.real univ = b - a := by
    rw [show ν = volume.restrict (Icc a b) from rfl,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc_of_le hab.le]
  rw [integral_sub hf (integrable_const C), integral_const, hc, smul_eq_mul] at hpos
  exact (not_lt_of_ge h) (sub_pos.mp hpos)

theorem integrable_boundary (w : X → X → ℝ) (z : X → ℝ)
    (hs : ∀ x y, w x y = w y x) (a b : ℝ) :
    IntegrableOn (fun t => boundary w (threshold z t)) (Icc a b) := by
  have hsym : IntegrableOn (fun t => symmetricCut w (threshold z t)) (Icc a b) :=
    integrable_finsetSum _ (fun x _ =>
      integrable_finsetSum _ fun y _ => integrable_edge a b z x y (w x y))
  have he : (fun t => boundary w (threshold z t)) =
      fun t => (1/2 : ℝ) * symmetricCut w (threshold z t) := by
    funext t
    rw [symmetricCut_eq w hs]
    ring
  rw [he]
  exact hsym.const_mul _

/-- From the two surviving smoothing estimates, obtain the desired
replacement for a small-boundary cut. -/
theorem exists_threshold_replacement (w : X → X → ℝ) (μ z : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hμ : ∀ x, 0 ≤ μ x) (hz : ∀ x, 0 ≤ z x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x)
    (s : X → Bool) (M α κ : ℝ) (hMpos : 0 < M) (hα : 0 ≤ α) (hκ : 0 < κ)
    (hM : ∑ x, μ x * z x = M)
    (hb : boundary w s < κ * M / 64)
    (hnear : (∑ x, μ x * ((if s x then 1 else 0) - z x) ^ 2) ≤
      4 * boundary w s / κ)
    (henergy : energy w z ≤ α ^ 2 * M / 36) :
    ∃ t ∈ Icc (1/3 : ℝ) (2/3),
      (∑ x, if s x ≠ threshold z t x then μ x else 0) ≤ 9 * M / 16 ∧
      boundary w (threshold z t) ≤ α * M := by
  have h := integrated_boundary_bound w z μ hn hz hs hrow M hM hMpos.le
  have hroot : Real.sqrt (3 * M * energy w z) ≤ (α * M) / 3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hh := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 3*M by positivity)
    nlinarith only [hh, sq_nonneg (α * M)]
  have haverage :
      (∫ t in Icc (1/3 : ℝ) (2/3), boundary w (threshold z t)) ≤
        ((2/3 : ℝ) - 1/3) * (α * M) := by
    linarith only [h.trans hroot]
  obtain ⟨t, ht, hbt⟩ := exists_interval_le_average
    (fun t => boundary w (threshold z t)) (by norm_num)
    (integrable_boundary w z hs _ _) (α * M) haverage
  refine ⟨t, ht, ?_, hbt⟩
  have hdiv : 4 * boundary w s / κ ≤ M / 16 := by
    apply (div_le_iff₀ hκ).mpr
    linarith only [hb]
  have he := threshold_error μ hμ s z t ht.1 ht.2
  have hh := hnear.trans hdiv
  unfold threshold
  linarith only [he, hh]


open Finset WeightedCutGreedy WeightedCutGlobal WeightedCutIteration
variable [DecidableEq X]

theorem mass_symmetricDifference (μ : X → ℝ) (S F : Finset X) :
    mass μ (S \ F) + mass μ (F \ S) =
      ∑ x, if cutBits S x ≠ cutBits F x then μ x else 0 := by
  have he (A : Finset X) : mass μ A = ∑ x, if x ∈ A then μ x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  simp only [he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ F <;> simp [cutBits, hx, hy]

theorem partition_of_smoothing (w : X → X → ℝ) (μ : X → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∀ x y, w x y = w y x) (hrow : ∀ x, ∑ y, w x y = μ x)
    (α κ : ℝ) (hα : 0 ≤ α) (hκ : 0 < κ) (R : Finset X)
    (smooth : Finset X → X → ℝ)
    (hgood : ∀ S ⊆ Finset.univ \ R, 0 < mass μ S →
      α * mass μ S < boundary w (cutBits S) →
      (∀ x, 0 ≤ smooth S x) ∧ (∑ x, μ x * smooth S x = mass μ S) ∧
      (∑ x, μ x * ((if cutBits S x then 1 else 0) - smooth S x) ^ 2) ≤
        4 * boundary w (cutBits S) / κ ∧
      energy w (smooth S) ≤ α ^ 2 * mass μ S / 36) :
    ∃ (blocks : List (Finset X)) (label : X → Option (Fin blocks.length)),
      (∀ x, label x = none ↔ x ∈ R) ∧
      (∀ x i, label x = some i ↔ x ∈ blocks.get i) ∧
      (∀ i, Expands μ (fun F => boundary w (cutBits F)) (κ / 64) (blocks.get i)) ∧
      (∑ j, boundary w (fun x => decide (label x = j))) ≤
        2 * boundary w (cutBits R) + (32 * α / 7) * mass μ (Finset.univ \ R) := by
  apply partition_with_boundary μ hμ w hn hs (κ / 64) α hα R
  intro S hS hM hsmall
  by_cases hb : boundary w (cutBits S) ≤ α * mass μ S
  · refine ⟨S, ?_, hb⟩
    calc
      mass μ (S \ S) + mass μ (S \ S) = 0 := by simp [mass]
      _ ≤ _ := div_nonneg
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => hμ x)) (by norm_num)
  · obtain ⟨hz, hm, hclose, he⟩ := hgood S hS hM (lt_of_not_ge hb)
    have hsmall' : boundary w (cutBits S) < κ * mass μ S / 64 := by
      linarith only [hsmall]
    obtain ⟨t, _, ht, hc⟩ := exists_threshold_replacement w μ (smooth S)
      hn hμ hz hs hrow (cutBits S) (mass μ S) α κ hM hα hκ hm hsmall' hclose he
    let F := Finset.univ.filter (fun x => t ≤ smooth S x)
    have hF : cutBits F = threshold (smooth S) t := by
      funext x
      simp [cutBits, F, threshold]
    refine ⟨F, ?_, ?_⟩
    · rwa [mass_symmetricDifference, hF]
    · rwa [hF]

end Papers.LowTotalDegree.BCSHalting.WeightedCutReplacement
