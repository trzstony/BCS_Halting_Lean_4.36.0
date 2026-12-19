module

public import Papers.LowTotalDegree.BCSHalting.CornerProjectedBudget
public import Papers.LowTotalDegree.BCSHalting.TracialUnitaryQuotient
import Mathlib.Tactic

/-! Preserve finitely many exact tracial sign identities in one rank-
normalized polar component. Sign factors commute with the cut, so only
two polar-generator replacements are paid per identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CornerSignIdentities

open Filter Matrix Finset CornerBasisTransfer CornerWordTransport CornerWordLocalEnvelope
open CornerProjectedBudget UniformWordProjections SlofstraSixRows TracialUnitaryQuotient
open scoped BigOperators Topology Matrix.Norms.Frobenius ComplexOrder

section Restrict

variable {m : Type} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m ℂ

/-- Compression of a unitary commuting with the cut is already unitary
on that corner; no additional polar replacement is made. -/
def restrict (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U : unitary M) (hU : Commute (U : M) Q) : CornerUnitary Q where
  val := (U : M) * Q
  left := by rw [← Matrix.mul_assoc, ← hU.eq, Matrix.mul_assoc, hQQ]
  right := by rw [Matrix.mul_assoc, hQQ]
  gram := by
    have hU₀ : (↑U : M)ᴴ * (U : M) = 1 := Unitary.coe_star_mul_self U
    rw [conjTranspose_mul, hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (↑U : M)ᴴ,
      hU₀, one_mul, hQQ]
  cogram := by
    have hU₀ : (U : M) * (↑U : M)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [conjTranspose_mul, hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ,
      ← Matrix.mul_assoc, hU.eq, Matrix.mul_assoc, hU₀, mul_one]

set_option maxHeartbeats 700000 in
-- Expand the matrix equation without unfolding the coordinate isometries.
theorem covariance_local (Q : M) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (U S T : unitary M) (V : CornerUnitary Q)
    (hS : Commute (S : M) Q) (hT : Commute (T : M) Q) :
    ‖(product V (restrict Q hQ hQQ S hS)).val -
      (product (restrict Q hQ hQQ T hT) V).val‖ ≤
      2 * ‖(U : M) * Q - V.val‖ + ‖((U : M) * S - (T : M) * U) * Q‖ := by
  change ‖V.val * ((S : M) * Q) - ((T : M) * Q) * V.val‖ ≤ _
  have he : V.val * ((S : M) * Q) - ((T : M) * Q) * V.val =
      ((V.val - (U : M) * Q) * (S : M) + ((U : M) * S - (T : M) * U) * Q) +
        (T : M) * ((U : M) * Q - V.val) := by
    rw [hS.eq, ← Matrix.mul_assoc V.val Q, V.right, Matrix.mul_assoc (T : M) Q, V.left,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc (U : M) Q, ← hS.eq, ← Matrix.mul_assoc (U : M), Matrix.mul_assoc (T : M)]
    abel
  rw [he]
  calc
    _ ≤ ‖(V.val - (U : M) * Q) * (S : M)‖ +
        ‖((U : M) * S - (T : M) * U) * Q‖ + ‖(T : M) * ((U : M) * Q - V.val)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = _ := by
      rw [frobenius_mul_unitary S, frobenius_unitary_mul T, norm_sub_rev V.val]
      ring

end Restrict

variable {N : ℕ → ℕ} {Y : ℕ → Type} [∀ i, Fintype (Y i)]
variable {R : Type} [Fintype R]
local notation "M" i => Matrix (Fin (N i)) (Fin (N i)) ℂ

def covarianceResidual (U S T : R → Seqs N) (i : ℕ) (r : R) : M i :=
  (U r i : M i) * (S r i : M i) - (T r i : M i) * (U r i : M i)

omit [Fintype R] in
theorem covarianceResidual_sq_tendsto (l : Filter ℕ) (U S T : R → Seqs N) (r : R)
    (hr : q l N (U r) * q l N (S r) = q l N (T r) * q l N (U r)) :
    Tendsto (fun i => ‖covarianceResidual U S T i r‖ ^ 2 / (N i : ℝ)) l (𝓝 0) := by
  rw [← map_mul, ← map_mul] at hr
  have ht := ((q_eq_iff l N _ _).mp hr).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0), hsDistance, Fintype.card_fin, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)] at ht
  exact ht

theorem covariance_cost_tendsto [∀ i, Nonempty (Fin (N i))]
    (l : Filter ℕ) (Q : (i : ℕ) → Y i → M i)
    (hQ : ∀ i, Partition (Q i)) (hn : ∀ i y, Q i y ≠ 0)
    (U S T : R → Seqs N)
    (hEq : ∀ r, q l N (U r) * q l N (S r) = q l N (T r) * q l N (U r)) :
    Tendsto (fun i => ∑ y, mass (Q i y) * cost Q (covarianceResidual U S T) i y) l (𝓝 0) := by
  have hsum := tendsto_finsetSum Finset.univ (fun r (_ : r ∈ Finset.univ) =>
    covarianceResidual_sq_tendsto l U S T r (hEq r))
  simp only [Finset.sum_const_zero, ← Finset.sum_div] at hsum
  apply hsum.congr
  intro i
  exact (weighted_cost Q _ i (hQ i) (fun y => (trace_pos Q i y (hQ i) (hn i y)).ne')).symm

def restricted (Q : (i : ℕ) → Y i → Matrix (Fin (N i)) (Fin (N i)) ℂ)
    (y : ∀ i, Y i) (hQ : ∀ i, Partition (Q i)) (B : ∀ i, CornerCoordinates (Q i (y i)))
    (S : Seqs N) (hS : ∀ i, Commute (S i : Matrix (Fin (N i)) (Fin (N i)) ℂ) (Q i (y i))) :
    Seqs (fun i => rank (B i)) :=
  fun i => cornerUnitary (B i)
    (CornerSignIdentities.restrict (Q i (y i)) ((hQ i).pos (y i)).isHermitian
      ((hQ i).idem (y i)) (S i) (hS i))

end Papers.LowTotalDegree.BCSHalting.CornerSignIdentities
