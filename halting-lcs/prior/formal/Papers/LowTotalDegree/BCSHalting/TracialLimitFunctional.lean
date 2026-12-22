module

public import Papers.LowTotalDegree.BCSHalting.TracialQuotientStar
public import Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace
public import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic

/-! The ultralimit of normalized matrix traces descends to a faithful
positive tracial functional on the algebraic metric quotient. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialLimitFunctional

open Matrix Filter Topology TracialMatrixQuotient TracialQuotientStar
open TracialCoordinateTrace

variable {ι : Type} (dim : ι → ℕ) (ω : Ultrafilter ι)

def traceSeq (A : BSeq dim) (i : ι) : ℂ := τ dim i (A.val i)

theorem trace_limit_exists (A : BSeq dim) :
    ∃ z : ℂ, Tendsto (traceSeq dim A) ω (𝓝 z) := by
  obtain ⟨K, _, hK⟩ := bounded_norm₂ dim A
  let S := Metric.closedBall (0 : ℂ) K
  have hS : S ∈ ω.map (traceSeq dim A) := by
    change ∀ᶠ i in (ω : Filter ι), traceSeq dim A i ∈ S
    apply Eventually.of_forall
    intro i
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (τ_norm_le dim i _).trans (hK i)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) K).ultrafilter_le_nhds' _ hS
  exact ⟨z, hz⟩

def seqTrace (A : BSeq dim) : ℂ := limUnder ω (traceSeq dim A)

theorem tendsto_seqTrace (A : BSeq dim) :
    Tendsto (traceSeq dim A) ω (𝓝 (seqTrace dim ω A)) :=
  tendsto_nhds_limUnder (trace_limit_exists dim ω A)

theorem traceSeq_null (A : BSeq dim) (hA : Null dim (ω : Filter ι) A) :
    Tendsto (traceSeq dim A) ω (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
    (fun _ => norm_nonneg _) (fun i => τ_norm_le dim i _)

theorem seqTrace_congr (A B : BSeq dim) (h : Null dim (ω : Filter ι) (A - B)) :
    seqTrace dim ω A = seqTrace dim ω B := by
  have hDiff := traceSeq_null dim ω (A - B) h
  have hLimit := (tendsto_seqTrace dim ω A).sub (tendsto_seqTrace dim ω B)
  have he : traceSeq dim (A - B) = fun i => traceSeq dim A i - traceSeq dim B i :=
    funext fun i => τ_sub dim i (A.val i) (B.val i)
  rw [he] at hDiff
  exact sub_eq_zero.mp (tendsto_nhds_unique hLimit hDiff)

def traceFun : RingQuotient dim ω → ℂ :=
  Quotient.lift (seqTrace dim ω) (by
    intro A B h
    exact seqTrace_congr dim ω A B ((Submodule.quotientRel_def _).1 h))

theorem traceFun_q (A : BSeq dim) : traceFun dim ω (q dim ω A) = seqTrace dim ω A := rfl

theorem trace_one (hd : ∀ᶠ i in (ω : Filter ι), 0 < dim i) :
    traceFun dim ω 1 = 1 := by
  change seqTrace dim ω 1 = 1
  apply tendsto_nhds_unique (tendsto_seqTrace dim ω 1)
  exact tendsto_const_nhds.congr' (hd.mono (fun i hi => (τ_one dim i hi).symm))

theorem trace_zero : traceFun dim ω 0 = 0 := by
  change seqTrace dim ω 0 = 0
  exact tendsto_nhds_unique (tendsto_seqTrace dim ω 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [traceSeq, τ]))

theorem trace_add (a b : RingQuotient dim ω) :
    traceFun dim ω (a + b) = traceFun dim ω a + traceFun dim ω b := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    induction b using Quotient.inductionOn' with
    | _ B =>
      change seqTrace dim ω (A + B) = seqTrace dim ω A + seqTrace dim ω B
      exact tendsto_nhds_unique (tendsto_seqTrace dim ω (A + B))
        (((tendsto_seqTrace dim ω A).add (tendsto_seqTrace dim ω B)).congr'
          (Eventually.of_forall fun i => (τ_add dim i (A.val i) (B.val i)).symm))

theorem trace_mul_comm (a b : RingQuotient dim ω) :
    traceFun dim ω (a * b) = traceFun dim ω (b * a) := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    induction b using Quotient.inductionOn' with
    | _ B =>
      change seqTrace dim ω (A * B) = seqTrace dim ω (B * A)
      exact congrArg (limUnder (ω : Filter ι))
        (funext fun i => τ_mul_comm dim i (A.val i) (B.val i))

theorem star_mul_self_limit (A : BSeq dim) :
    Tendsto (fun i => norm₂ dim i (A.val i) ^ 2) ω
      (𝓝 ((seqTrace dim ω (star A * A)).re)) := by
  have H := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_seqTrace dim ω (star A * A))
  exact H.congr' (Eventually.of_forall fun i => τ_star_mul_self_re dim i (A.val i))

theorem trace_positive (a : RingQuotient dim ω) : 0 ≤ (traceFun dim ω (star a * a)).re := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    change 0 ≤ (seqTrace dim ω (star A * A)).re
    exact ge_of_tendsto (star_mul_self_limit dim ω A)
      (Eventually.of_forall fun i => sq_nonneg _)

theorem trace_faithful (a : RingQuotient dim ω)
    (h : (traceFun dim ω (star a * a)).re = 0) : a = 0 := by
  induction a using Quotient.inductionOn' with
  | _ A =>
    change (seqTrace dim ω (star A * A)).re = 0 at h
    have hLim := star_mul_self_limit dim ω A
    rw [h] at hLim
    have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hLim
    change q dim ω A = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change Tendsto (fun i => norm₂ dim i (A.val i)) ω (𝓝 0)
    have he : (Real.sqrt ∘ fun i => norm₂ dim i (A.val i) ^ 2) =
        fun i => norm₂ dim i (A.val i) :=
      funext fun i => Real.sqrt_sq (norm₂_nonneg dim i _)
    simpa only [he, Real.sqrt_zero] using hRoot

end Papers.LowTotalDegree.BCSHalting.TracialLimitFunctional
