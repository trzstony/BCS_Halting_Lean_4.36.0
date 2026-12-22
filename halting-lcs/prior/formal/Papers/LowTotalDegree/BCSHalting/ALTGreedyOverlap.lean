module

public import Papers.LowTotalDegree.BCSHalting.ALTGreedyPotential
public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
import Mathlib.Tactic

/-! The actual Hilbert–Schmidt overlap needed by the greedy potential.
The two squared distance bounds imply the overlap using genuine
projection traces on the original matrix space. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTGreedyOverlap

open Matrix Round ALTNormalizedCoarea ALTProjectionTrace ALTGreedyPotential
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "M" => Matrix d d ℂ

omit [Nonempty d] in
theorem normalizedDist_identity (P F : M) (hP : IsProj P) (hF : IsProj F) :
    normalizedDistSq P F =
      normalizedTrace F + normalizedTrace P - 2 * normalizedTrace (P * F) := by
  unfold normalizedDistSq normalizedTrace
  rw [projection_dist_sq_trace P F hP.1 hP.2 hF.1 hF.2, sub_div, add_div, mul_div_assoc]

omit [Nonempty d] [DecidableEq d] in
theorem normalizedTrace_mul_comm (P F : M) :
    normalizedTrace (P * F) = normalizedTrace (F * P) := by
  unfold normalizedTrace
  rw [Matrix.trace_mul_comm P F]

omit [Nonempty d] in
theorem trace_half_of_close (B P F : M) (hP : IsProj P) (hF : IsProj F)
    (hPB : P ≤ B) (hNear : normalizedDistSq P F ≤ normalizedTrace P) :
    normalizedTrace F / 2 ≤ normalizedTrace (F * B) := by
  rw [normalizedDist_identity P F hP hF, normalizedTrace_mul_comm P F] at hNear
  have h' : normalizedTrace F / 2 ≤ normalizedTrace (F * P) := by linarith only [hNear]
  exact h'.trans (trace_mul_mono F P B hF.posSemidef hPB)

theorem trace_half_of_two_distances (B P Q F : M) (hQ : IsProj Q) (hF : IsProj F)
    (hQB : Q ≤ B) (hSame : normalizedTrace Q = normalizedTrace P)
    (h1 : normalizedDistSq P F ≤ (9 / 16) * normalizedTrace P)
    (h2 : normalizedDistSq Q P ≤ (1 / 256) * normalizedTrace P) :
    normalizedTrace F / 2 ≤ normalizedTrace (F * B) := by
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  let t := normalizedTrace P * Fintype.card d
  have ht : 0 ≤ t := by
    rw [show t = normalizedTrace Q * Fintype.card d by rw [hSame]]
    exact mul_nonneg (div_nonneg (Complex.nonneg_iff.mp hQ.posSemidef.trace_nonneg).1 hd.le) hd.le
  have h1' : ‖F - P‖ ^ 2 ≤ (9 / 16) * t := by
    unfold normalizedDistSq at h1
    have hh := (div_le_iff₀ hd).mp h1
    simpa only [t, mul_assoc] using hh
  have h2' : ‖P - Q‖ ^ 2 ≤ (1 / 256) * t := by
    unfold normalizedDistSq at h2
    have hh := (div_le_iff₀ hd).mp h2
    simpa only [t, mul_assoc] using hh
  have hA : ‖F - P‖ ≤ (3 / 4) * √t := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt ht]
    norm_num
    exact h1'
  have hB : ‖P - Q‖ ≤ (1 / 16) * √t := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt ht]
    norm_num
    exact h2'
  have hTri : ‖F - Q‖ ≤ ‖F - P‖ + ‖P - Q‖ := by
    rw [show F - Q = (F - P) + (P - Q) by abel]
    exact norm_add_le _ _
  have he : ‖F - Q‖ ≤ √t :=
    hTri.trans ((add_le_add hA hB).trans (by nlinarith [Real.sqrt_nonneg t]))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [Real.sq_sqrt ht] at hSq
  apply trace_half_of_close B Q F hQ hF hQB
  unfold normalizedDistSq
  rw [hSame]
  exact (div_le_iff₀ hd).mpr hSq

end Papers.LowTotalDegree.BCSHalting.ALTGreedyOverlap
