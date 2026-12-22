import Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary
import Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace

set_option autoImplicit false
open scoped BigOperators Topology Matrix.Norms.Frobenius

namespace HaltingLCS.DetectingSupport

open Filter Matrix
open Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
open Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary
open Papers.LowTotalDegree.BCSHalting.TracialMatrixQuotient
open Papers.LowTotalDegree.BCSHalting.TracialCoordinateTrace

noncomputable section

/-- The Frobenius corner normalization used in the finite inequalities
is exactly the paper's normalized Hilbert–Schmidt norm divided by the
square root of normalized projection mass. -/
theorem corner_eq_tracial {d : ℕ} (hd : 0 < d)
    (e A : Matrix (Fin d) (Fin d) ℂ) (hE : e.IsHermitian) (hee : e * e = e) :
    atCorner e A ‖e‖ =
      norm₂ (fun _ : Unit => d) () (A * e) /
        Real.sqrt (τ (fun _ : Unit => d) () e).re := by
  have hsq := τ_star_mul_self_re (fun _ : Unit => d) () e
  rw [hE.eq, hee] at hsq
  rw [hsq, Real.sqrt_sq (by unfold norm₂; positivity)]
  have hs : Real.sqrt (d : ℝ) ≠ 0 := by
    exact (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  simp only [atCorner, norm₂]
  rw [div_div_div_cancel_right₀ hs]

/-- An explicit uniform squared bound tending to zero gives norm
convergence for every choice of coefficients (also for varying spaces). -/
theorem uniformly_null_of_square_bound {ι : Type*} {f : Filter ι} {J : ι → Type*}
    (u : (i : ι) → J i → ℝ) (c : ι → ℝ)
    (hpos : ∀ i x, 0 ≤ u i x) (hc : ∀ i, 0 ≤ c i)
    (hu : ∀ i x, u i x ^ 2 ≤ c i) (h₀ : Tendsto c f (𝓝 0))
    (x : ∀ i, J i) : Tendsto (fun i => u i (x i)) f (𝓝 0) := by
  have hS : Tendsto (fun i => Real.sqrt (c i)) f (𝓝 0) := by simpa using h₀.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    (fun i => hpos i (x i))
  intro i
  apply (sq_le_sq₀ (hpos i (x i)) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (hc i)]
  exact hu i (x i)

theorem multiplication_budget_tendsto {ι : Type*} {f : Filter ι}
    (α μC μM : ι → ℝ) (hα : Tendsto α f (𝓝 0)) (hC : Tendsto μC f (𝓝 0))
    (hM : Tendsto μM f (𝓝 0)) :
    Tendsto (fun i => 16 * μM i + 25 * (8 * Real.sqrt (256 * μC i + 18496 * α i) +
      184 * α i)) f (𝓝 0) := by
  have hS : Tendsto (fun i => 256 * μC i + 18496 * α i) f (𝓝 0) := by
    simpa using (hC.const_mul 256).add (hα.const_mul 18496)
  have hR : Tendsto (fun i => Real.sqrt (256 * μC i + 18496 * α i)) f (𝓝 0) := by
    simpa using hS.sqrt
  have hB : Tendsto (fun i => 8 * Real.sqrt (256 * μC i + 18496 * α i) + 184 * α i)
      f (𝓝 0) := by simpa using (hR.const_mul 8).add (hα.const_mul 184)
  simpa using (hM.const_mul 16).add (hB.const_mul 25)

end

end HaltingLCS.DetectingSupport
