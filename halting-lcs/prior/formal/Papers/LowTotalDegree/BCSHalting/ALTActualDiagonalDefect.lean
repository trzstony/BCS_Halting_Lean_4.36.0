module

public import Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowerDecay
public import Papers.LowTotalDegree.BCSHalting.ALTCompletedReblock
import Mathlib.Tactic

/-! The uniform scalar diagonal operator error of actual smoothing is at
most the square root of the common energy-decay rate. This supplies the
second ultraproduct input of ALT Theorem 5.2. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalDefect

open Matrix Filter Round ALTActualGapSmoothing ALTTracialTransition TracialHilbertAction
open ALTDiagonalPowerDecay ALTFiniteExpandingPartition ALTMatrixSmoothing ALTProjectionThreshold
open scoped Matrix.Norms.Frobenius ComplexOrder Topology InnerProductSpace

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k] [Nonempty d]
local notation "M" => Matrix d d ℂ

omit [Nonempty d] in
theorem scalar_residual_contracts (p X : M) (hp : IsProj p) (hP : p ≠ 0)
    (hL : p * X = X) :
    ‖X - (X.trace / p.rank) • p‖ ≤ ‖X‖ := by
  let a : ℂ := X.trace / p.rank
  let Y := X - a • p
  let Z := a • p
  have hp' : (p.rank : ℂ) ≠ 0 := by
    have ht := ALTMaximalBadFamily.trace_ge_one ⟨hp.1, hp.2⟩ hP
    change 1 ≤ ALTTraceCoverage.traceR p at ht
    rw [← ALTSpectralRankTrace.rank_proj_trace p hp.1 hp.2] at ht
    exact_mod_cast (show p.rank ≠ 0 by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le ht)))
  have hT : Y.trace = 0 := by
    unfold Y
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_rank_of_proj p hp]
    simp only [a, smul_eq_mul, div_mul_cancel₀ _ hp', sub_self]
  have hYL : p * Y = Y := by rw [Matrix.mul_sub, Matrix.mul_smul, hp.2, hL]
  have h1 : (Yᴴ * Z).trace = 0 := by
    unfold Z
    rw [mul_smul_comm, Matrix.trace_smul]
    have h : Yᴴ * p = Yᴴ := by
      simpa only [Matrix.conjTranspose_mul, hp.1] using congrArg Matrix.conjTranspose hYL
    rw [h, Matrix.trace_conjTranspose, hT, star_zero, smul_zero]
  have h2 : (Zᴴ * Y).trace = 0 := by
    have h := congrArg star h1
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using h
  have hYZ : X = Y + Z := by dsimp [Y, Z]; abel
  have he : ‖X‖ ^ 2 = ‖Y‖ ^ 2 + ‖Z‖ ^ 2 := by
    rw [hYZ]
    simp only [frobenius_sq_trace, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Complex.add_re, h1, h2, add_zero, zero_add]
  change ‖Y‖ ≤ ‖X‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
     (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem scalar_operator_decay (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i : Fin D.kept ⊕ Fin D.discarded)
    (hP : D.block i ≠ 0) (X : M) (hL : D.block i * X = X) (hR : X * D.block i = X)
    (N : ℕ) :
    ‖(transition D.units ^ N) X - (X.trace / (D.block i).rank) • D.block i‖ ≤
      Real.sqrt ((1 - gap) ^ N) * ‖X‖ := by
  have h₀ := pow_nonneg (sub_nonneg.mpr hgap) N
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt h₀]
  apply (scalar_diagonal_power U gap edit hgap D i hP X hL hR N).trans
  apply mul_le_mul_of_nonneg_left _ h₀
  exact pow_le_pow_left₀ (norm_nonneg _)
    (scalar_residual_contracts _ _ (D.block_projection i) hP hL) 2

theorem scalar_decay_rate_tendsto (Ω : Ultrafilter ℕ) (gap : ℝ) (hPos : 0 < gap)
    (hLe : gap ≤ 1) (N : ℕ → ℕ) (hN : Tendsto N Ω atTop) :
    Tendsto (fun i => Real.sqrt ((1 - gap) ^ N i)) Ω (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hLe)
    (show 1 - gap < 1 by linarith)).comp hN
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h

end Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalDefect
