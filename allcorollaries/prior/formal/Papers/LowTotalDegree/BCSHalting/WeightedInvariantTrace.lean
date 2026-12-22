module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantAlgebra
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Tactic

/-! The actual arbitrary-weight ultralimit trace and its definite
inner product on the bounded weighted null quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Finset Topology
open scoped BigOperators

section Coordinate

variable {Y : Type} [Fintype Y]

def weightedTrace (μ : Y → ℝ) (f : Y → ℂ) : ℂ := ∑ x, (μ x : ℂ) * f x

theorem weightedTrace_add (μ : Y → ℝ) (f g : Y → ℂ) :
    weightedTrace μ (f + g) = weightedTrace μ f + weightedTrace μ g := by
  simp only [weightedTrace, Pi.add_apply, mul_add, sum_add_distrib]

theorem weightedTrace_sub (μ : Y → ℝ) (f g : Y → ℂ) :
    weightedTrace μ (f - g) = weightedTrace μ f - weightedTrace μ g := by
  simp only [weightedTrace, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem weightedTrace_star (μ : Y → ℝ) (f : Y → ℂ) :
    weightedTrace μ (star f) = star (weightedTrace μ f) := by
  simp [weightedTrace, mul_comm]

theorem weightedTrace_smul (μ : Y → ℝ) (f : Y → ℂ) (a : ℂ) :
    weightedTrace μ (a • f) = a * weightedTrace μ f := by
  simp only [weightedTrace, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem weightedTrace_gram (μ : Y → ℝ) (f : Y → ℂ) :
    (weightedTrace μ (star f * f)).re = massSq μ f := by
  rw [weightedTrace, Complex.re_sum, massSq]
  refine sum_congr rfl fun x _ => ?_
  change (((μ x : ℂ) * (star (f x) * f x))).re = _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.sq_norm]

theorem weightedTrace_norm_le (μ : Y → ℝ) (f : Y → ℂ) (hμ : ∀ x, 0 ≤ μ x)
    (hSum : ∑ x, μ x = 1) : ‖weightedTrace μ f‖ ≤ Real.sqrt (massSq μ f) := by
  have h₁ : ‖weightedTrace μ f‖ ≤ ∑ x, μ x * ‖f x‖ := by
    unfold weightedTrace
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ x)]
  have h₂ : (∑ x, μ x * ‖f x‖) =
      ∑ x, Real.sqrt (μ x) * (Real.sqrt (μ x) * ‖f x‖) := by
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hμ x)]
  have h₃ : (∑ x, Real.sqrt (μ x) ^ 2) = 1 := by
    calc
      _ = ∑ x, μ x := sum_congr rfl fun x _ => Real.sq_sqrt (hμ x)
      _ = 1 := hSum
  have h₄ : (∑ x, (Real.sqrt (μ x) * ‖f x‖) ^ 2) = massSq μ f := by
    exact sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hμ x)]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Y)
    (fun x => Real.sqrt (μ x)) (fun x => Real.sqrt (μ x) * ‖f x‖)
  rw [h₃, h₄, Real.sqrt_one, one_mul] at hCS
  exact h₁.trans (h₂.le.trans hCS)

end Coordinate

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
variable (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

def traceSequence (f : BoundedSeq X) (i : ℕ) : ℂ := weightedTrace (μ i) (f.val i)

include hμ hSum in
theorem traceLimit_exists (f : BoundedSeq X) :
    ∃ z, Tendsto (traceSequence μ f) ω (𝓝 z) := by
  obtain ⟨K, hK⟩ := f.property
  let S := Metric.closedBall (0 : ℂ) (max K 0)
  have hS : S ∈ ω.map (traceSequence μ f) := by
    change ∀ᶠ i in (ω : Filter ℕ), traceSequence μ f i ∈ S
    apply Eventually.of_forall
    intro i
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    unfold traceSequence weightedTrace
    refine (norm_sum_le _ _).trans ?_
    have hsum : (∑ x, μ i x * max K 0) = max K 0 := by rw [← sum_mul, hSum, one_mul]
    rw [← hsum]
    apply sum_le_sum
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ i x)]
    exact mul_le_mul_of_nonneg_left ((hK i x).trans (le_max_left ..)) (hμ i x)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) (max K 0)).ultrafilter_le_nhds' _ hS
  exact ⟨z, hz⟩

def seqTrace (f : BoundedSeq X) : ℂ := limUnder ω (traceSequence μ f)

include hμ hSum in
theorem tendsto_seqTrace (f : BoundedSeq X) :
    Tendsto (traceSequence μ f) ω (𝓝 (seqTrace μ ω f)) :=
  tendsto_nhds_limUnder (traceLimit_exists μ hμ hSum ω f)

include hμ hSum in
theorem traceSequence_null {f : BoundedSeq X} (hf : L2Null μ ω f) :
    Tendsto (traceSequence μ f) ω (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hNorm : Tendsto (fun i => Real.sqrt (massSq (μ i) (f.val i))) ω (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hf.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNorm
    (fun _ => norm_nonneg _) (fun i => weightedTrace_norm_le _ _ (hμ i) (hSum i))

include hμ hSum in
theorem seqTrace_congr {f g : BoundedSeq X} (h : L2Null μ ω (f - g)) :
    seqTrace μ ω f = seqTrace μ ω g := by
  have hL := (tendsto_seqTrace μ hμ hSum ω f).sub (tendsto_seqTrace μ hμ hSum ω g)
  have hR := traceSequence_null μ hμ hSum ω h
  have he : traceSequence μ (f - g) = fun i => traceSequence μ f i - traceSequence μ g i :=
    funext fun i => weightedTrace_sub (μ i) (f.val i) (g.val i)
  rw [he] at hR
  exact sub_eq_zero.mp (tendsto_nhds_unique hL hR)

def traceQuot : Quot μ hμ ω → ℂ :=
  Quotient.lift (seqTrace μ ω) (by
    intro f g h
    exact seqTrace_congr μ hμ hSum ω ((Submodule.quotientRel_def _).1 h))

theorem traceQuot_mk (f : BoundedSeq X) :
    traceQuot μ hμ hSum ω (mkClass μ hμ ω f) = seqTrace μ ω f := rfl

include hμ hSum in
theorem square_limit (f : BoundedSeq X) :
    Tendsto (fun i => massSq (μ i) (f.val i)) ω
      (𝓝 ((seqTrace μ ω (star f * f)).re)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_seqTrace μ hμ hSum ω (star f * f))
  exact h.congr' (Eventually.of_forall fun i => weightedTrace_gram (μ i) (f.val i))

theorem trace_positive (a : Quot μ hμ ω) :
    0 ≤ (traceQuot μ hμ hSum ω (star a * a)).re := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    change 0 ≤ (seqTrace μ ω (star f * f)).re
    exact ge_of_tendsto (square_limit μ hμ hSum ω f)
      (Eventually.of_forall fun i => massSq_nonneg (μ i) _ (hμ i))

theorem trace_faithful (a : Quot μ hμ ω) (ha : (traceQuot μ hμ hSum ω (star a * a)).re = 0) :
    a = 0 := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    change (seqTrace μ ω (star f * f)).re = 0 at ha
    have h := square_limit μ hμ hSum ω f
    rw [ha] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem traceQuot_add (a b : Quot μ hμ ω) :
    traceQuot μ hμ hSum ω (a + b) =
      traceQuot μ hμ hSum ω a + traceQuot μ hμ hSum ω b := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    induction b using Quotient.inductionOn' with
    | _ g =>
      change seqTrace μ ω (f + g) = seqTrace μ ω f + seqTrace μ ω g
      refine tendsto_nhds_unique (tendsto_seqTrace μ hμ hSum ω (f + g)) ?_
      exact ((tendsto_seqTrace μ hμ hSum ω f).add
        (tendsto_seqTrace μ hμ hSum ω g)).congr' (Eventually.of_forall
          fun i => (weightedTrace_add (μ i) (f.val i) (g.val i)).symm)

theorem traceQuot_smul (c : ℂ) (a : Quot μ hμ ω) :
    traceQuot μ hμ hSum ω (c • a) = c * traceQuot μ hμ hSum ω a := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    change seqTrace μ ω (c • f) = c * seqTrace μ ω f
    refine tendsto_nhds_unique (tendsto_seqTrace μ hμ hSum ω (c • f)) ?_
    exact (tendsto_const_nhds.mul (tendsto_seqTrace μ hμ hSum ω f)).congr'
      (Eventually.of_forall fun i => (weightedTrace_smul (μ i) (f.val i) c).symm)

theorem traceQuot_star (a : Quot μ hμ ω) :
    traceQuot μ hμ hSum ω (star a) = star (traceQuot μ hμ hSum ω a) := by
  induction a using Quotient.inductionOn' with
  | _ f =>
    change seqTrace μ ω (star f) = star (seqTrace μ ω f)
    refine tendsto_nhds_unique (tendsto_seqTrace μ hμ hSum ω (star f)) ?_
    exact (tendsto_seqTrace μ hμ hSum ω f).star.congr'
      (Eventually.of_forall fun i => (weightedTrace_star (μ i) (f.val i)).symm)

/-- The exactly realized pre-Hilbert core, including positive
definiteness on the weighted null quotient. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (Quot μ hμ ω) where
  inner a b := traceQuot μ hμ hSum ω (star a * b)
  conj_inner_symm a b := by
    change star (traceQuot μ hμ hSum ω (star b * a)) = traceQuot μ hμ hSum ω (star a * b)
    rw [← traceQuot_star, star_mul, star_star]
  re_inner_nonneg := trace_positive μ hμ hSum ω
  add_left a b c := by rw [star_add, add_mul, traceQuot_add]
  smul_left a b c := by
    change traceQuot μ hμ hSum ω (star (c • a) * b) =
      star c * traceQuot μ hμ hSum ω (star a * b)
    rw [star_smul, smul_mul_assoc, traceQuot_smul]
  definite a h := trace_faithful μ hμ hSum ω a (by rw [h]; rfl)

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
