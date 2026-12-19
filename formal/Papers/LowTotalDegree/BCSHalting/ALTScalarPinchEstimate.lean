module

public import Papers.LowTotalDegree.BCSHalting.ALTFiniteExpandingPartition
import Mathlib.Tactic

/-! The finite estimate behind ALT Corollary 5.1: once pinched to block
corners, the exact scalar expectation is close at the original energy
cost. Supports and all averages are the actual finite matrices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTScalarPinchEstimate

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTGreedyReducing
open ALTGlobalCornerEdit ALTFiniteExpandingPartition ALTRectEnergy
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k I : Type} [Fintype d] [DecidableEq d] [Fintype k] [Fintype I]
local notation "M" => Matrix d d ℂ
local notation "comm" => ALTResolventAlgebra.commutator

def pinch (P : I → M) (X : M) : M := ∑ i, P i * X * P i

def scalarPinch (P : I → M) (X : M) : M :=
  ∑ i, ((P i * X * P i).trace / (P i).rank) • P i

theorem energy_pinch_pieces (U : k → unitary M) (P : I → M) (X : M)
    (hP : ∀ i, IsProj (P i)) (hO : ∀ i j, i ≠ j → P i * P j = 0)
    (hS : ∑ i, P i = 1) (hU : ∀ j i, (U j : M) * P i = P i * (U j : M)) :
    (∑ i, normalizedEnergy U (P i * X * P i)) ≤ normalizedEnergy U X := by
  let Y (j : k) := comm (U j : M) X
  have hC (j : k) (i : I) :
      comm (U j : M) (P i * X * P i) = P i * Y j * P i := by
    unfold Y ALTResolventAlgebra.commutator
    have h1 : (U j : M) * ((P i * X) * P i) = P i * ((U j : M) * X) * P i := by
      rw [← Matrix.mul_assoc (U j : M) (P i * X), ← Matrix.mul_assoc (U j : M) (P i) X,
        hU j i]
      simp only [Matrix.mul_assoc]
    have h2 : (P i * X * P i) * (U j : M) = P i * (X * (U j : M)) * P i := by
      rw [Matrix.mul_assoc (P i * X) (P i), ← hU j i, ← Matrix.mul_assoc (P i * X),
        Matrix.mul_assoc (P i) X]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
  have he (j : k) :
      (∑ i, ‖comm (U j : M) (P i * X * P i)‖ ^ 2) ≤ ‖Y j‖ ^ 2 := by
    rw [norm_sq_rows P hP hO hS (Y j)]
    apply Finset.sum_le_sum
    intro i _
    rw [hC]
    apply rect_right_mul_sq_le
    simpa only [(hP i).1, (hP i).2] using (hP i).one_sub.posSemidef
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset k)) fun j _ => he j
  change (∑ i, (∑ j, ‖comm (U j : M) (P i * X * P i)‖ ^ 2) / denom d k) ≤
    (∑ j, ‖Y j‖ ^ 2) / denom d k
  rw [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset I))]
  exact div_le_div_of_nonneg_right h (by unfold denom; positivity)

theorem norm_sq_scalar_pinch (P : I → M) (X : M)
    (hP : ∀ i, IsProj (P i)) (hO : ∀ i j, i ≠ j → P i * P j = 0) :
    ‖pinch P X - scalarPinch P X‖ ^ 2 =
      ∑ i, ‖P i * X * P i - ((P i * X * P i).trace / (P i).rank) • P i‖ ^ 2 := by
  let V (i : I) := P i * X * P i - ((P i * X * P i).trace / (P i).rank) • P i
  have hPV (i : I) : P i * V i = V i := by
    unfold V
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (P i) (P i * X), ← Matrix.mul_assoc (P i) (P i),
      (hP i).2, Matrix.mul_smul, (hP i).2]
  unfold pinch scalarPinch
  rw [← Finset.sum_sub_distrib]
  change ‖∑ i, V i‖ ^ 2 = _
  apply norm_sum_orthogonal
  intro i j hij
  have h : (V i)ᴴ * P i = (V i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, (hP i).1] using
      congrArg Matrix.conjTranspose (hPV i)
  calc
    _ = (V i)ᴴ * (P i * P j) * V j := by
      rw [← Matrix.mul_assoc (V i)ᴴ (P i), h, Matrix.mul_assoc, hPV j]
    _ = 0 := by rw [hO i j hij, Matrix.mul_zero, Matrix.zero_mul]

set_option maxHeartbeats 800000 in
-- Match the dependent projection fibers with the finite sum of their scalar errors.
theorem finite_scalar_pinch [Nonempty d] [Nonempty k] (U : k → unitary M)
    (gap edit : ℝ) (D : ExpandingPartition U gap edit) (X : M) :
    gap * (‖pinch D.block X - scalarPinch D.block X‖ ^ 2 / Fintype.card d) ≤
      normalizedEnergy D.units X := by
  let P := D.block
  let W := D.units
  have hg (i : Fin D.kept ⊕ Fin D.discarded) :
      gap * (‖P i * X * P i - ((P i * X * P i).trace / (P i).rank) • P i‖ ^ 2 /
        Fintype.card d) ≤ normalizedEnergy W (P i * X * P i) := by
    by_cases hz : P i = 0
    · simp [hz, normalizedEnergy, ALTMatrixCoarea.energy]
    · apply D.scalar_gap i hz
      · rw [← Matrix.mul_assoc (P i) (P i * X), ← Matrix.mul_assoc (P i) (P i),
          (D.block_projection i).2]
      · rw [Matrix.mul_assoc (P i * X), (D.block_projection i).2]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i
  rw [← Finset.mul_sum, ← Finset.sum_div] at h
  change gap * (‖pinch P X - scalarPinch P X‖ ^ 2 / Fintype.card d) ≤ normalizedEnergy W X
  rw [norm_sq_scalar_pinch P X D.block_projection D.block_orthogonal]
  exact h.trans (energy_pinch_pieces W P X D.block_projection D.block_orthogonal
    D.block_sum D.reduce)

end Papers.LowTotalDegree.BCSHalting.ALTScalarPinchEstimate
