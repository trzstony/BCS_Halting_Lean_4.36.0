module

public import Papers.LowTotalDegree.BCSHalting.TracialBoundedClosure
import Mathlib.Tactic

/-! Countable tracial diagonal selection with a coordinatewise restriction.
The selected representative preserves every coordinate constraint, in
particular membership in chosen commutative center balls. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.TracialCoordinateClosed

open Filter Topology Matrix TracialMatrixQuotient TracialBoundedClosure
open scoped Matrix.Norms.Frobenius

variable {H : Type} [NormedAddCommGroup H]
variable (dim : ℕ → ℕ)

def carrier (L : ∀ i, M dim i → Prop) (f : BSeq dim → H) (K : ℝ) : Set H :=
  {v | ∃ A, BoundBy dim K A ∧ (∀ i, L i (A.val i)) ∧ f A = v}

set_option maxHeartbeats 700000 in
-- Simultaneously elaborate the dimension-dependent matrix quotients and the filter limits.
/-- Any closed-under-coordinate-selection family of matrices with a
common multiplier bound is closed in the completed tracial metric.
The predicate itself need not have a finite description. -/
theorem carrier_closed_local (L : ∀ i, M dim i → Prop) (l : Filter ℕ) [NeBot l]
    (hl : Tendsto id l atTop)
    (f : BSeq dim → H) (hNorm : ∀ A B : BSeq dim,
      Tendsto (fun i => norm₂ dim i (A.val i - B.val i)) l (𝓝 ‖f A - f B‖))
    (K : ℝ) (hK : 0 ≤ K) : IsClosed (carrier dim L f K) := by
  apply isClosed_of_closure_subset
  intro z hz
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hPick (j : ℕ) : ∃ A : BSeq dim, BoundBy dim K A ∧ (∀ i, L i (A.val i)) ∧
      dist z (f A) < r ^ j / 4 := by
    obtain ⟨_, ⟨A, hA, hL, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hz (r ^ j / 4) (by positivity)
    exact ⟨A, hA, hL, hd⟩
  choose A hA hL hdist using hPick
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
  exact ⟨B, diagonal_bound dim K hK A hA d, fun i => hL (d i) i, (dist_eq_zero.mp he).symm⟩

end Papers.LowTotalDegree.BCSHalting.TracialCoordinateClosed
