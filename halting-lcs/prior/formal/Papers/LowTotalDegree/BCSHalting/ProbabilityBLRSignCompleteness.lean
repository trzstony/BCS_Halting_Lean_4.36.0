module

public import Papers.LowTotalDegree.BCSHalting.ProbabilityBLRMaskedSigns
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Completeness of measurable signs in Hamming distance on the original
probability space. The fixed signs form a closed complete subspace. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ProbabilityBLRSignCompleteness

open MeasureTheory Filter Set Topology
open ProbabilityBLRMaskedSigns ProbabilityBLRInvariantSigma ProbabilityBLRCodeSeparation
open scoped MeasureTheory symmDiff

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A measurable representative of a negative event, equipped with a
pseudometric which identifies representatives up to a null event. -/
structure Signs where
  neg : Set X
  measurable_neg : MeasurableSet neg

/-- Retain the normalization measure as a parameter of the pseudometric space. -/
def Events (_μ : Measure X) : Type := Signs (X := X)

instance : PseudoMetricSpace (Events μ) where
  dist a b := μ.real (a.neg ∆ b.neg)
  dist_self a := by
    simp [Set.bot_eq_empty]
  dist_comm a b := congrArg μ.real (symmDiff_comm a.neg b.neg)
  dist_triangle a b c := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
      (measure_symmDiff_le a.neg b.neg c.neg (μ := μ))
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h

theorem dist_def (a b : Events μ) : dist a b = μ.real (a.neg ∆ b.neg) := rfl

/-- The sign embedding is exact on the squared L² distances. -/
def embed (a : Events μ) : Lp ℝ 2 μ := masked μ MeasurableSet.univ a.measurable_neg

theorem embed_dist (a b : Events μ) : dist (embed μ a) (embed μ b) ^ 2 = 4 * dist a b := by
  rw [dist_eq_norm]
  exact square_distance μ a.measurable_neg b.measurable_neg

private theorem embed_ae (a : Events μ) : embed μ a =ᵐ[μ] signValue a.neg := by
  have h := masked_ae μ MeasurableSet.univ a.measurable_neg
  rw [Set.indicator_univ] at h
  exact h

private theorem embed_ae_range (a : Events μ) :
    ∀ᵐ x ∂μ, embed μ a x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
  filter_upwards [embed_ae μ a] with x h
  by_cases hx : x ∈ a.neg
  · rw [h, signValue_mem a.neg hx]
    simp
  · rw [h, signValue_notMem a.neg hx]
    simp

/-- No atoms, separability of the underlying space, or approximability of
the action are needed for the sign Cauchy limit. -/
theorem complete_events : CompleteSpace (Events μ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hCauchy : CauchySeq (fun i => embed μ (f i)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hf (ε ^ 2 / 4) (by positivity)
    refine ⟨n, fun i hi j hj => ?_⟩
    have h := embed_dist μ (f i) (f j)
    apply (sq_lt_sq₀ (dist_nonneg (x := embed μ (f i)) (y := embed μ (f j))) hε.le).mp
    rw [h]
    rw [mul_comm 4]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (hn i hi j hj)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hCauchy
  obtain ⟨k, _, hK⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hV : ∀ᵐ x ∂μ, v x ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    filter_upwards [hK, ae_all_iff.mpr (fun i => embed_ae_range μ (f (k i)))] with x ht hr
    exact (isClosed_singleton.union isClosed_singleton).mem_of_tendsto ht
      (Eventually.of_forall hr)
  let w := (Lp.aestronglyMeasurable v).mk v
  have hvw : v =ᵐ[μ] w := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hwMeas : Measurable w := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  let a : Events μ := ⟨w ⁻¹' Set.Iio (0 : ℝ), hwMeas measurableSet_Iio⟩
  have hav : embed μ a = v := by
    apply Lp.ext
    filter_upwards [embed_ae μ a, hV, hvw] with x hs hV' hw
    rcases Set.mem_insert_iff.mp hV' with h | h
    · rw [hs, signValue_mem a.neg (by change w x < 0; rw [← hw, h]; norm_num), h]
    · have h' := Set.mem_singleton_iff.mp h
      rw [hs, signValue_notMem a.neg (by change ¬ w x < 0; rw [← hw, h']; norm_num), h']
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hv (2 * Real.sqrt ε)
    (mul_pos (by norm_num) (Real.sqrt_pos.2 hε))
  refine ⟨n, fun i hi => ?_⟩
  have hb := hn i hi
  change dist (embed μ (f i)) v < _ at hb
  rw [← hav] at hb
  have hs := (sq_lt_sq₀ (dist_nonneg (x := embed μ (f i)) (y := embed μ a))
    (by positivity)).mpr hb
  rw [embed_dist μ, mul_pow, Real.sq_sqrt hε.le] at hs
  linarith only [hs]

end Papers.LowTotalDegree.BCSHalting.ProbabilityBLRSignCompleteness
