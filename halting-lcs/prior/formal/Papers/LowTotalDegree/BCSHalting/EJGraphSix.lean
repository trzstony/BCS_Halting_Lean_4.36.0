module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! The octahedral graph on the six ordered pairs of distinct colors,
numbered 12, 13, 21, 23, 31, 32. The Laplacian's first positive
eigenvalue is at least 4, proved directly as a Hilbert-space
sum-of-squares identity. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJGraphSix

open scoped BigOperators InnerProductSpace

abbrev Vert := Fin 6

def opposite : Vert → Vert := ![2, 4, 0, 5, 1, 3]
def shortA : Vert → Vert := ![1, 0, 3, 2, 5, 4]
def shortB : Vert → Vert := ![5, 3, 4, 1, 2, 0]

theorem opposite_involutive : Function.Involutive opposite := by
  intro i
  fin_cases i <;> decide

def Adj (i j : Vert) : Prop := j ≠ i ∧ j ≠ opposite i

instance decidableAdj (i j : Vert) : Decidable (Adj i j) := by
  unfold Adj
  infer_instance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def laplacian (f : Vert → H) (i : Vert) : H :=
  (4 : ℝ) • f i - ∑ j : Vert, if Adj i j then f j else 0

theorem laplacian_apply (f : Vert → H) (i : Vert) :
    laplacian f i = (5 : ℝ) • f i + f (opposite i) - ∑ j, f j := by
  fin_cases i <;>
    simp [laplacian, Fin.sum_univ_succ, Adj, opposite] <;> module

theorem laplacian_zero_mean (f : Vert → H) (hf : ∑ i, f i = 0) :
    4 * (∑ i, ‖f i‖ ^ 2) ≤ ∑ i, ⟪f i, laplacian f i⟫_ℝ := by
  have hP : ∑ i, ‖f (opposite i)‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, opposite]
    ring
  have hSpl (i : Vert) : ⟪f i, laplacian f i⟫_ℝ =
      5 * ‖f i‖ ^ 2 + ⟪f i, f (opposite i)⟫_ℝ := by
    rw [laplacian_apply, hf, sub_zero, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hSq (i : Vert) : ‖f i + f (opposite i)‖ ^ 2 =
      ‖f i‖ ^ 2 + 2 * ⟪f i, f (opposite i)⟫_ℝ + ‖f (opposite i)‖ ^ 2 := by
    rw [norm_add_sq_real]
  simp_rw [hSpl, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : 0 ≤ ∑ i, ‖f i + f (opposite i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [hSq, Finset.sum_add_distrib, ← Finset.mul_sum, hP] at hs
  linarith only [hs]

def energy (f : Vert → H) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, if Adj i j then ‖f i - f j‖ ^ 2 else 0

theorem energy_eq_laplacian (f : Vert → H) :
    energy f = ∑ i, ⟪f i, laplacian f i⟫_ℝ := by
  have hsq (i j : Vert) : ‖f i - f j‖ ^ 2 =
      ‖f i‖ ^ 2 - 2 * ⟪f i, f j⟫_ℝ + ‖f j‖ ^ 2 := norm_sub_sq_real _ _
  simp only [energy, laplacian, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_sum]
  simp [Fin.sum_univ_succ, Adj, opposite, hsq]
  have h (i j : Vert) : ⟪f i, f j⟫_ℝ = ⟪f j, f i⟫_ℝ := real_inner_comm _ _
  ring_nf

theorem energy_zero_mean (f : Vert → H) (hf : ∑ i, f i = 0) :
    4 * (∑ i, ‖f i‖ ^ 2) ≤ energy f := by
  rw [energy_eq_laplacian]
  exact laplacian_zero_mean f hf


omit [InnerProductSpace ℝ H] in
/-- Each short edge occurs once as an outgoing short edge at each
endpoint. Each long edge occurs once as the long side in the six
oriented triangles. -/
theorem energy_triangle_count (f : Vert → H) :
    2 * energy f =
      ∑ i : Vert, (‖f i - f (shortA i)‖ ^ 2 + ‖f i - f (shortB i)‖ ^ 2 +
        2 * ‖f (shortA i) - f (shortB i)‖ ^ 2) := by
  simp [energy, Fin.sum_univ_succ, Adj, opposite, shortA, shortB]
  have h (i j : Vert) : ‖f i - f j‖ = ‖f j - f i‖ := norm_sub_rev _ _
  ring_nf
  grind

end Papers.LowTotalDegree.BCSHalting.EJGraphSix
