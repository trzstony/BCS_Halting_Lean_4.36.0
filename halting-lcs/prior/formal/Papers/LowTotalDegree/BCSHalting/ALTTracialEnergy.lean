module

public import Papers.LowTotalDegree.BCSHalting.ALTTracialTransition
import Mathlib.Tactic

/-! The precise normalized matrix Dirichlet form converges to the
quadratic energy of the actual completed conjugation action. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy

open Matrix Filter ALTMatrixCoarea ALTNormalizedCoarea ALTMatrixSmoothing
open ALTTracialTransition TracialMatrixQuotient TracialDenseBounds TracialHilbertAction
open SlofstraSixRows
open scoped Matrix.Norms.Frobenius Topology

variable {k : Type} [Fintype k]
variable (dim : ℕ → ℕ) (Ω : Ultrafilter ℕ)

def completedEnergy (U : k → Units dim) (x : L2 dim Ω) : ℝ :=
  (∑ g, ‖completedConj dim Ω (U g) x - x‖ ^ 2) / (4 * (Fintype.card k : ℝ))

theorem comm_norm_eq_conj {n : Type} [Fintype n] [DecidableEq n]
    (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ‖(u : Matrix n n ℂ) * X - X * (u : Matrix n n ℂ)‖ = ‖conjMap u X - X‖ := by
  have hu : (u : Matrix n n ℂ) * (u : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self u
  have he : ((u : Matrix n n ℂ) * X - X * (u : Matrix n n ℂ)) * (u : Matrix n n ℂ)ᴴ =
      conjMap u X - X := by
    rw [conjMap_apply, Matrix.sub_mul, Matrix.mul_assoc X, hu, Matrix.mul_one]
  rw [← he]
  exact (frobenius_mul_unitary (star u) _).symm

theorem normalized_energy_formula (U : k → Units dim) (i : ℕ) (X : M dim i) :
    normalizedEnergy (fun g => U g i) X =
      (∑ g, norm₂ dim i (conjMap (U g i) X - X) ^ 2) / (4 * (Fintype.card k : ℝ)) := by
  unfold normalizedEnergy energy denom norm₂
  simp_rw [comm_norm_eq_conj]
  simp only [Fintype.card_fin, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (dim i : ℝ)),
    ← Finset.sum_div]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem energy_norm_limit (U : k → Units dim) (X : BSeq dim) :
    Tendsto (fun i => normalizedEnergy (fun g => U g i) (X.val i)) Ω
      (𝓝 (completedEnergy dim Ω U (dense dim Ω X))) := by
  simp_rw [normalized_energy_formula dim U]
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro g _
  have he (i : ℕ) : (sequenceConj dim (U g) X).val i = conjMap (U g i) (X.val i) :=
    evaluate_conj dim (U g) X i
  have h := (dense_dist_limit dim Ω (sequenceConj dim (U g) X) X).pow 2
  simpa only [he, dense_sequenceConj] using h

end Papers.LowTotalDegree.BCSHalting.ALTTracialEnergy
