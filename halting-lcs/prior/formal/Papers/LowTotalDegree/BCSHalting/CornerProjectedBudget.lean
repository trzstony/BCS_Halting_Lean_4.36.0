module

public import Papers.LowTotalDegree.BCSHalting.CornerWordLocalEnvelope
import Mathlib.Tactic

/-! Finitely many ambient matrix identities can be carried to the same
rank-normalized selected corner. The weighted local error pays for each
ambient identity once, independently of the number of blocks. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerProjectedBudget

open Filter Matrix Finset CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope
open UniformWordProjections CornerWordTable SlofstraSixRows
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

variable {N : ℕ → ℕ} {Y : ℕ → Type}
variable {R : Type} [Fintype R]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

def cost (q : (i : ℕ) → Y i → M i) (D : (i : ℕ) → R → M i) (i : ℕ) (y : Y i) : ℝ :=
  (∑ r, ‖D i r * q i y‖ ^ 2) / (q i y).trace.re

theorem cost_nonneg (q : (i : ℕ) → Y i → M i) (D : (i : ℕ) → R → M i)
    (i : ℕ) (y : Y i) (ht : 0 ≤ (q i y).trace.re) :
    0 ≤ cost q D i y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht

theorem trace_pos [∀ i, Nonempty (Fin (N i))]
    (q : (i : ℕ) → Y i → M i) (i : ℕ) [Fintype (Y i)] (y : Y i)
    (hq : Partition (q i)) (hn : q i y ≠ 0) : 0 < (q i y).trace.re := by
  have he := mass_pos (hq.pos y).isHermitian (hq.idem y) hn
  exact (div_pos_iff_of_pos_right (by positivity)).mp he

theorem weighted_cost (q : (i : ℕ) → Y i → M i) (D : (i : ℕ) → R → M i)
    (i : ℕ) [Fintype (Y i)] (hq : Partition (q i)) (ht : ∀ y, (q i y).trace.re ≠ 0) :
    (∑ y, mass (q i y) * cost q D i y) = (∑ r, ‖D i r‖ ^ 2) / (N i : ℝ) := by
  have he (y : Y i) : mass (q i y) * cost q D i y =
      (∑ r, ‖D i r * q i y‖ ^ 2) / (N i : ℝ) := by
    unfold mass cost
    rw [Fintype.card_fin]
    field_simp [ht y]
  simp only [he, ← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun r _ => projected_energy hq (D i r))]

theorem projected_norm_le (q : (i : ℕ) → Y i → M i) (D : (i : ℕ) → R → M i)
    (i : ℕ) (y : Y i) (ht : 0 < (q i y).trace.re) (r : R) :
    ‖D i r * q i y‖ / Real.sqrt (q i y).trace.re ≤ Real.sqrt (cost q D i y) := by
  apply (Real.le_sqrt (by positivity) (cost_nonneg q D i y ht.le)).2
  rw [div_pow, Real.sq_sqrt ht.le, cost]
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun t _ => sq_nonneg ‖D i t * q i y‖) (Finset.mem_univ r)) ht.le

theorem projected_norm_tendsto (l : Filter ℕ) (q : (i : ℕ) → Y i → M i)
    (D : (i : ℕ) → R → M i) (y : (i : ℕ) → Y i)
    (ht : ∀ i, 0 < (q i (y i)).trace.re) (hc : Tendsto (fun i => cost q D i (y i)) l (𝓝 0))
    (r : R) :
    Tendsto (fun i => ‖D i r * q i (y i)‖ / Real.sqrt (q i (y i)).trace.re) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Real.sqrt_zero] using hc.sqrt) (fun _ => by positivity)
    (fun i => projected_norm_le q D i (y i) (ht i) r)

theorem hsDistance_corners {i : ℕ} {Q : M i} (B : CornerCoordinates Q)
    (hQ : 0 < Q.trace.re) (hN : 0 < N i) (V W : CornerUnitary Q) :
    hsDistance (cornerUnitary B V) (cornerUnitary B W) =
      ‖V.val - W.val‖ / Real.sqrt Q.trace.re := by
  have hd := mass_distance B V W
  rw [Fintype.card_fin] at hd
  have hN0 : (N i : ℝ) ≠ 0 := by positivity
  have ha : Q.trace.re * hsDistance (cornerUnitary B V) (cornerUnitary B W) ^ 2 =
      ‖V.val - W.val‖ ^ 2 := by
    rw [div_mul_eq_mul_div] at hd
    exact (div_left_inj₀ hN0).mp hd
  have hs : hsDistance (cornerUnitary B V) (cornerUnitary B W) ^ 2 =
      (‖V.val - W.val‖ / Real.sqrt Q.trace.re) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hQ.le, eq_div_iff hQ.ne', mul_comm]
    exact ha
  exact (sq_eq_sq₀ (by unfold hsDistance; positivity) (by positivity)).mp hs

end Papers.LowTotalDegree.BCSHalting.CornerProjectedBudget
