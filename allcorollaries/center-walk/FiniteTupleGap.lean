import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Finset
open scoped BigOperators

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Displacement changes by at most twice the distance for every unitary
operator, including the one block-diagonal encoder per root type. -/
theorem change_vector (U : H ≃ₗᵢ[ℂ] H) (X Y : H) :
    ‖U Y - Y‖ ≤ ‖U X - X‖ + 2 * ‖X - Y‖ := by
  have h₁ := dist_triangle (U Y) (U X) Y
  have h₂ := dist_triangle (U X) X Y
  simp only [dist_eq_norm] at h₁ h₂
  rw [← map_sub, U.norm_map, norm_sub_rev Y X] at h₁
  linarith

/-- Exact constant obtained by putting together auxiliary projection,
one balanced encoder per pair, and the H displacement bound. The
hypotheses isolate the two group-specific projections (Y and Z); no
inequality for the finite tuple itself is assumed. -/
theorem finite_tuple_gap {K R : Type} [Fintype K]
    (U : K → H ≃ₗᵢ[ℂ] H) (T : R → H ≃ₗᵢ[ℂ] H) (which : R → K)
    (X Y Z : H) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁)
    (hAux : ‖X - Y‖ ≤ c₁ * Real.sqrt (∑ k, ‖U k X - X‖ ^ 2))
    (hEnc : ∀ r, ‖T r Y - Y‖ ≤ 2 * ‖U (which r) Y - Y‖)
    (hH : ∀ δ : ℝ, 0 ≤ δ → (∀ r, ‖T r Y - Y‖ ≤ δ) → ‖Y - Z‖ ≤ c₂ * δ) :
    ‖X - Z‖ ^ 2 ≤ (c₁ + 2 * c₂ * (1 + 2 * c₁)) ^ 2 * ∑ k, ‖U k X - X‖ ^ 2 := by
  let E := ∑ k, ‖U k X - X‖ ^ 2
  let ε := Real.sqrt E
  have hE : 0 ≤ E := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hε₂ : ε ^ 2 = E := Real.sq_sqrt hE
  have hU (k : K) : ‖U k X - X‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε).mp
    rw [hε₂]
    exact Finset.single_le_sum (f := fun k => ‖U k X - X‖ ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ k)
  have hz := hH (2 * (1 + 2 * c₁) * ε) (by positivity) (by
    intro r
    have h := change_vector (U (which r)) X Y
    change ‖X - Y‖ ≤ c₁ * ε at hAux
    nlinarith only [h, hAux, hU (which r), hEnc r])
  have ht := dist_triangle X Y Z
  simp only [dist_eq_norm] at ht
  have hb : ‖X - Z‖ ≤ (c₁ + 2 * c₂ * (1 + 2 * c₁)) * ε := by
    change ‖X - Y‖ ≤ c₁ * ε at hAux
    nlinarith only [ht, hAux, hz]
  have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [mul_pow, hε₂] at h

end HaltingLCS.CenterWalk
