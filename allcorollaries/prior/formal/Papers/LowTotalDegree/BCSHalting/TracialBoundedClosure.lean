module

public import Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
public import Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Uniformly multiplier-bounded matrix classes are closed in the L²
completion. Diagonal selection reuses the same growing-stage argument
as smoothing powers. The abstract embedding hypothesis below is the
exact normalized HS limit formula, not a boundedness hypothesis. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialBoundedClosure

open Filter Topology Matrix TracialMatrixQuotient
open scoped Matrix.Norms.Frobenius

variable {H : Type} [NormedAddCommGroup H]
variable (dim : ℕ → ℕ)

def BoundBy (K : ℝ) (A : BSeq dim) : Prop :=
  ∀ i (X : M dim i), ‖A.val i * X‖ ≤ K * ‖X‖ ∧ ‖X * A.val i‖ ≤ K * ‖X‖

def carrier (f : BSeq dim → H) (K : ℝ) : Set H :=
  {v | ∃ A, BoundBy dim K A ∧ f A = v}

/-- Selecting one coordinate from each member of a uniformly bounded
family keeps the same multiplier bound, with no dimension factor. -/
def diagonal (K : ℝ) (hK : 0 ≤ K) (A : ℕ → BSeq dim) (hA : ∀ j, BoundBy dim K (A j))
    (depth : ℕ → ℕ) : BSeq dim :=
  ⟨fun i => (A (depth i)).val i, ⟨K, hK, fun i => hA (depth i) i⟩⟩

theorem diagonal_bound (K : ℝ) (hK : 0 ≤ K) (A : ℕ → BSeq dim)
    (hA : ∀ j, BoundBy dim K (A j)) (depth : ℕ → ℕ) :
    BoundBy dim K (diagonal dim K hK A hA depth) :=
  fun i => hA (depth i) i

set_option maxHeartbeats 700000 in
-- Simultaneously elaborate the dimension-dependent matrix quotients and the filter limits.
/-- The uniform ball of matrix classes is already closed in any normed
space into which the normalized HS metric embeds by its filter limits. -/
theorem carrier_closed (l : Filter ℕ) [NeBot l] (hl : Tendsto id l atTop)
    (f : BSeq dim → H) (hNorm : ∀ A B : BSeq dim,
      Tendsto (fun i => norm₂ dim i (A.val i - B.val i)) l (𝓝 ‖f A - f B‖))
    (K : ℝ) (hK : 0 ≤ K) : IsClosed (carrier dim f K) := by
  apply isClosed_of_closure_subset
  intro z hz
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hPick (j : ℕ) : ∃ A : BSeq dim, BoundBy dim K A ∧ dist z (f A) < r ^ j / 4 := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hz (r ^ j / 4) (by positivity)
    exact ⟨A, hA, hd⟩
  choose A hA hdist using hPick
  let e (i j k : ℕ) := norm₂ dim i ((A j).val i - (A k).val i)
  have hPair (j k : ℕ) (hjk : j ≤ k) : ‖f (A j) - f (A k)‖ ≤ r ^ j / 2 := by
    have hpow : r ^ k ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1.le hjk
    rw [← dist_eq_norm]
    have h := dist_triangle_left (f (A j)) (f (A k)) z
    linarith only [h, hdist j, hdist k, hpow]
  have hEst (j k : ℕ) (_ : 1 ≤ j) (hjk : j ≤ k) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in l, e i j k ≤ r ^ j + δ := by
    have h : ‖f (A j) - f (A k)‖ < r ^ j + δ := by
      linarith only [hPair j k hjk, hδ, pow_nonneg hr.le j]
    exact (hNorm (A j) (A k)).eventually_le_const h
  obtain ⟨d, hd, _, hGood⟩ := SmoothingDiagonal.exists_depth l hl e r hEst
  let B := diagonal dim K hK A hA d
  have hSlack : Tendsto (fun i => (1 : ℝ) / ((d i : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  have hDb (j : ℕ) (hj : 1 ≤ j) : dist (f (A j)) (f B) ≤ r ^ j := by
    rw [dist_eq_norm]
    have hBnd : ∀ᶠ i in l, norm₂ dim i ((A j).val i - B.val i) ≤
        r ^ j + 1 / ((d i : ℝ) + 1) := by
      filter_upwards [hd.eventually_ge_atTop j] with i hi
      exact hGood i j (d i) hj hi le_rfl
    have hlim : Tendsto (fun i => r ^ j + 1 / ((d i : ℝ) + 1)) l (𝓝 (r ^ j)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hSlack
    exact le_of_tendsto_of_tendsto (hNorm (A j) B) hlim hBnd
  have hf : ∀ᶠ j in atTop, dist z (f B) ≤ r ^ j / 4 + r ^ j := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact (dist_triangle _ (f (A j)) _).trans (add_le_add (hdist j).le (hDb j hj))
  have hp : Tendsto (fun j : ℕ => r ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have hlim : Tendsto (fun j : ℕ => r ^ j / 4 + r ^ j) atTop (𝓝 0) := by
    simpa only [zero_div, add_zero] using (hp.div_const 4).add hp
  have he : dist z (f B) = 0 := le_antisymm (ge_of_tendsto hlim hf) dist_nonneg
  exact ⟨B, diagonal_bound dim K hK A hA d, (dist_eq_zero.mp he).symm⟩

end Papers.LowTotalDegree.BCSHalting.TracialBoundedClosure
