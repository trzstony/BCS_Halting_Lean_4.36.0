module

public import Papers.LowTotalDegree.OptimalSupport
public import Papers.LowTotalDegree.SpectralCut
import Mathlib.Tactic

/-! The finite-law joint-measurement statement and its exact error-parameter reduction. -/

@[expose] public section

namespace Papers.LowTotalDegree.Joint.Setup

open Matrix Finset Filter

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
  (S : Setup d ι)

open scoped Classical in
/-- Finite-sampling version of the conclusion of the label-free theorem, including its
outcome cap. The value is the source's expected correlation by `Setup.value_eq`. -/
def JointConclusion (A ε ζ : ℝ) : Prop :=
  ∃ F : (ι → Bool) → Matrix d d ℂ, IsPOVM F ∧
    (univ.filter fun s => F s ≠ 0).card ≤ Fintype.card d ^ 2 + 1 ∧
    1 - S.value F ≤ 2 ^ 16 * A ^ 2 * √(ε ^ (1 / 4 : ℝ) + ζ)

/-- The failure contradiction at all positive budgets yields the exact theorem bound,
also when the headline bound is zero. No exact-gap argument is needed in that case:
the optimum is attained, and must beat every positive deficit. -/
theorem jointConclusion_of_failure {A ε ζ : ℝ} (hA : 1 ≤ A) (hR : S.Rob A ε ζ)
    (hContr : ∀ c : ℝ, 0 < c → ε ^ (1 / 4 : ℝ) + ζ ≤ c ^ 2 / (2 ^ 32 * A ^ 4) →
      (∀ F, IsPOVM F → S.value F < 1 - c) → False) :
    S.JointConclusion A ε ζ := by
  classical
  obtain ⟨F, hF, hFmax, hFcard⟩ := S.exists_opt_sparse
  refine ⟨F, hF, hFcard, ?_⟩
  have hA0 : 0 < A := by linarith
  have hE := S.comm_error_nonneg hR.comm
  have hζ := Rob.slack_nonneg S hR
  let x : ℝ := ε ^ (1 / 4 : ℝ) + ζ
  have hx : 0 ≤ x := by unfold x; positivity
  let c : ℝ := 2 ^ 16 * A ^ 2 * √x
  change 1 - S.value F ≤ c
  by_contra! hf
  by_cases hc : 0 < c
  · have hsmall : x ≤ c ^ 2 / (2 ^ 32 * A ^ 4) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold c
      rw [mul_pow, mul_pow, Real.sq_sqrt hx]
      ring_nf
      rfl
    exact hContr c hc hsmall (fun G hG => (hFmax G hG).trans_lt (by linarith))
  · have hzero : c = 0 := (le_of_not_gt hc).antisymm (by unfold c; positivity)
    have hfac : 0 < (2 : ℝ) ^ 16 * A ^ 2 := by positivity
    have hsqrt : √x = 0 := (mul_eq_zero.mp hzero).resolve_left hfac.ne'
    have hx0 : x = 0 := by simpa [hsqrt] using (Real.sq_sqrt hx).symm
    let b := (1 - S.value F) / 2
    have hb : 0 < b := by dsimp [b]; linarith
    have hsmall : x ≤ b ^ 2 / (2 ^ 32 * A ^ 4) := by rw [hx0]; positivity
    exact hContr b hb hsmall (fun G hG => (hFmax G hG).trans_lt (by dsimp [b]; linarith))

end Papers.LowTotalDegree.Joint.Setup
