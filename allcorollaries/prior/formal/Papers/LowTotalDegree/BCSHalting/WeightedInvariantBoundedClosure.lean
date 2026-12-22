module

public import Papers.LowTotalDegree.BCSHalting.WeightedInvariantCompletion
public import Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
import Mathlib.Tactic

/-! Weighted tracial diagonal lifting preserves a uniform sup bound and
every coordinatewise constraint. This is independent of the matrix case. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedInvariant

open Filter Set UniformSpace
open scoped BigOperators Topology

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
variable (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x)
variable (hSum : ∀ i, ∑ x, μ i x = 1) (ω : Ultrafilter ℕ)

def boundedMem (K : ℝ) (f : BoundedSeq X) : Prop := ∀ i x, ‖f.val i x‖ ≤ K

def constrainedBall (q : ∀ i, (X i → ℂ) → Prop) (K : ℝ) : Set (L2 μ hμ hSum ω) :=
  {z | ∃ f : BoundedSeq X, boundedMem K f ∧
    (∀ i, q i (f.val i)) ∧ completeClass μ hμ hSum ω f = z}

theorem completeClass_distance_limit (f g : BoundedSeq X) :
    Tendsto (fun i => Real.sqrt (massSq (μ i) (f.val i - g.val i))) ω
      (𝓝 ‖completeClass μ hμ hSum ω f - completeClass μ hμ hSum ω g‖) := by
  have h := norm_completeClass_limit μ hμ hSum ω (f - g)
  rw [completeClass_sub] at h
  exact h

set_option maxHeartbeats 700000 in
-- Elaborate the dependent coordinatewise constraints together with their ultrafilter limits.
/-- A limit of uniformly bounded representatives admits a representative with
the same uniform bound and the same coordinatewise constraints. -/
theorem constrainedBall_isClosed (hω : Tendsto id (ω : Filter ℕ) atTop)
    (q : ∀ i, (X i → ℂ) → Prop) (K : ℝ) :
    IsClosed (constrainedBall μ hμ hSum ω q K) := by
  apply isClosed_of_closure_subset
  intro z hz
  let F := completeClass μ hμ hSum ω
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hPick (j : ℕ) : ∃ f : BoundedSeq X, boundedMem K f ∧
      (∀ i, q i (f.val i)) ∧ dist z (F f) < r ^ j / 4 := by
    obtain ⟨_, ⟨f, hK, hq, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.1 hz (r ^ j / 4) (by positivity)
    exact ⟨f, hK, hq, hd⟩
  choose A hA hq hdist using hPick
  let e (i j k : ℕ) := Real.sqrt (massSq (μ i) ((A j).val i - (A k).val i))
  have hPair (j k : ℕ) (hjk : j ≤ k) : ‖F (A j) - F (A k)‖ ≤ r ^ j / 2 := by
    have hpow : r ^ k ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1.le hjk
    rw [← dist_eq_norm]
    have h := dist_triangle_left (F (A j)) (F (A k)) z
    linarith only [h, hdist j, hdist k, hpow]
  have hEst (j k : ℕ) (_ : 1 ≤ j) (hjk : j ≤ k) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in (ω : Filter ℕ), e i j k ≤ r ^ j + δ := by
    have h : ‖F (A j) - F (A k)‖ < r ^ j + δ := by
      linarith only [hPair j k hjk, hδ, pow_nonneg hr.le j]
    exact (completeClass_distance_limit μ hμ hSum ω (A j) (A k)).eventually_le_const h
  obtain ⟨d, hd, _, hGood⟩ := SmoothingDiagonal.exists_depth ω hω e r hEst
  let B : BoundedSeq X := ⟨fun i => (A (d i)).val i, ⟨K, fun i => hA (d i) i⟩⟩
  have hSlack : Tendsto (fun i => (1 : ℝ) / ((d i : ℝ) + 1)) ω (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  have hDb (j : ℕ) (hj : 1 ≤ j) : dist (F (A j)) (F B) ≤ r ^ j := by
    rw [dist_eq_norm]
    have hBnd : ∀ᶠ i in (ω : Filter ℕ),
        Real.sqrt (massSq (μ i) ((A j).val i - B.val i)) ≤ r ^ j + 1 / ((d i : ℝ) + 1) := by
      filter_upwards [hd.eventually_ge_atTop j] with i hi
      exact hGood i j (d i) hj hi le_rfl
    have hlim : Tendsto (fun i => r ^ j + 1 / ((d i : ℝ) + 1)) ω (𝓝 (r ^ j)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hSlack
    exact le_of_tendsto_of_tendsto (completeClass_distance_limit μ hμ hSum ω (A j) B) hlim hBnd
  have hf : ∀ᶠ j in atTop, dist z (F B) ≤ r ^ j / 4 + r ^ j := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact (dist_triangle _ (F (A j)) _).trans (add_le_add (hdist j).le (hDb j hj))
  have hp : Tendsto (fun j : ℕ => r ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have hlim : Tendsto (fun j : ℕ => r ^ j / 4 + r ^ j) atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using (hp.div_const 4).add hp
  have he : dist z (F B) = 0 := le_antisymm (ge_of_tendsto hlim hf) dist_nonneg
  exact ⟨B, fun i => hA (d i) i, fun i => hq (d i) i, (dist_eq_zero.mp he).symm⟩

end Papers.LowTotalDegree.BCSHalting.WeightedInvariant
