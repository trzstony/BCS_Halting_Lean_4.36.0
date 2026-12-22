module

public import Papers.LowTotalDegree.BCSHalting.ALTActualHighLineMoment
public import Papers.LowTotalDegree.BCSHalting.ALTActualHighTransitivity
import Mathlib.Tactic

/-! Build the exact physical partial bridge used by transitivity from
one high eigenmatrix, in either orientation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighBridge

open Matrix Round ALTFiniteExpandingPartition ALTActualHighLineMoment ALTActualAllBadEdges
open ALTMatrixSmoothing ALTRectangularPartialBridge ALTActualPowerProductEnergy
open ALTActualHighEnergy ALTBadRectangleDefect ALTActualSymmetricPower
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

omit [Nonempty k] [Nonempty d] in
theorem power_dissipation_adj (U : k → unitary M) (N : ℕ) (X : M) :
    dissipation (transition U ^ N) Xᴴ = dissipation (transition U ^ N) X := by
  rw [dissipation, dissipation, Matrix.frobenius_norm_conjTranspose, power_adj]
  congr 1
  simp only [rInner, traceInner, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm]
  exact rInner_symm _ _

theorem high_bridge_of_eigenvector (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hi : D.block i ≠ 0) (hj : D.block j ≠ 0) (N : ℕ)
    (v : M) (hl : D.block i * v = v) (hr : v * D.block j = v)
    (hNorm : ‖v‖ ^ 2 = ((max (D.block i).rank (D.block j).rank : ℕ) : ℝ))
    (lam ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 8)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hLam : 1 - ρ ≤ lam)
    (hEig : (transition D.units ^ N) v = lam • v) :
    (1 - 3 * ρ) * (((max (D.block i).rank (D.block j).rank : ℕ) : ℝ)) ≤
      ((min (D.block i).rank (D.block j).rank : ℕ) : ℝ) ∧
    ∃ B : Bridge (D.block i) (D.block j),
      √(dissipation (transition D.units ^ N) B.val) ≤
        7 * √ρ * √(((max (D.block i).rank (D.block j).rank : ℕ) : ℝ)) := by
  let m : ℝ := (max (D.block i).rank (D.block j).rank : ℕ)
  have hU (x y : M) (hX : ‖x‖ ^ 2 = m) (hY : ‖y - x‖ ^ 2 ≤ 6 * ρ * m)
      (hEig' : (transition D.units ^ N) x = lam • x) :
      √(dissipation (transition D.units ^ N) y) ≤ 7 * √ρ * √m := by
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have he : ‖y - x‖ ≤ 3 * √ρ * √m := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hρ, Real.sq_sqrt hm]
      exact hY.trans (by nlinarith only [mul_nonneg hρ hm])
    have hX' : ‖x‖ = √m := by rw [← hX, Real.sqrt_sq (norm_nonneg _)]
    have h := polar_high_energy D.units N x y lam ρ hρ hLam hEig'
    rw [hX'] at h
    refine h.trans ?_
    calc
      _ ≤ √ρ * √m + 2 * (3 * √ρ * √m) := add_le_add le_rfl
        (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) he (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  by_cases hDim : (D.block j).rank ≤ (D.block i).rank
  · rw [max_eq_left hDim] at hNorm ⊢
    rw [min_eq_right hDim]
    obtain ⟨hRank, Z, _, hZ, hZp, hErr⟩ := high_rounded_witness U gap edit hgap D i j hi
      N v hl hr hDim hNorm lam ρ hρ hSmall hσ hLam hEig
    refine ⟨hRank, ⟨from_right_isometry _ _ Z (D.block_projection j) hZp hZ hDim, ?_⟩⟩
    simpa only [from_right_isometry, m, max_eq_left hDim] using hU v Z
      (by simpa only [m, max_eq_left hDim] using hNorm)
      (by simpa only [m, max_eq_left hDim] using hErr) hEig
  · have hDim' := (lt_of_not_ge hDim).le
    rw [max_eq_right hDim'] at hNorm ⊢
    rw [min_eq_left hDim']
    have hl' : D.block j * vᴴ = vᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection j).1] using
        congrArg Matrix.conjTranspose hr
    have hr' : vᴴ * D.block i = vᴴ := by
      simpa only [Matrix.conjTranspose_mul, (D.block_projection i).1] using
        congrArg Matrix.conjTranspose hl
    have hN : ‖vᴴ‖ ^ 2 = ((D.block j).rank : ℝ) := by
      simpa only [Matrix.frobenius_norm_conjTranspose] using hNorm
    have hEig' : (transition D.units ^ N) vᴴ = lam • vᴴ := by
      rw [power_adj, hEig, Matrix.conjTranspose_smul, star_trivial]
    obtain ⟨hRank, Z, _, hZ, hZp, hErr⟩ := high_rounded_witness U gap edit hgap D j i hj
      N vᴴ hl' hr' hDim' hN lam ρ hρ hSmall hσ hLam hEig'
    let B := from_right_isometry _ _ Z (D.block_projection i) hZp hZ hDim'
    refine ⟨hRank, ⟨B.adjoint (D.block_projection j) (D.block_projection i), ?_⟩⟩
    change √(dissipation (transition D.units ^ N) Zᴴ) ≤ _
    rw [power_dissipation_adj]
    simpa only [m, max_eq_right hDim'] using hU vᴴ Z
      (by simpa only [m, max_eq_right hDim'] using hN)
      (by simpa only [m, max_eq_right hDim'] using hErr) hEig'

end Papers.LowTotalDegree.BCSHalting.ALTActualHighBridge
