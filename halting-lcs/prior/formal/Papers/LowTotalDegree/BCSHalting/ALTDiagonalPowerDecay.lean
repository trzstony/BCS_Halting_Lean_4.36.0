module

public import Papers.LowTotalDegree.BCSHalting.ALTLazyMatrixDecay
import Mathlib.Tactic

/-! Uniform scalar-diagonal decay on the actual finite blocks. Squared
decay at depth N gives norm decay at depth 2N with the same gap constant. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowerDecay

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTMatrixSmoothing
open ALTFiniteExpandingPartition ALTBlockSmoothingProperties ALTLazyMatrixDecay
open ALTSpectralRankTrace ALTTraceCoverage
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k] [Nonempty d]
local notation "M" => Matrix d d ℂ

omit [Nonempty d] in
theorem transition_fixes_corner (U : k → unitary M) (p : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) : transition U p = p := by
  simpa only [Matrix.mul_one, transition_one] using transition_left_reduce U p 1 hp hU

omit [Nonempty d] in
theorem power_fixes_corner (U : k → unitary M) (p : M) (hp : p.IsHermitian)
    (hU : ∀ j, (U j : M) * p = p * (U j : M)) (N : ℕ) : (transition U ^ N) p = p := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ', mul_apply_eq_comp, ih, transition_fixes_corner U p hp hU]

omit [DecidableEq d] [Nonempty d] in
theorem trace_rank_of_proj (p : M) (hp : IsProj p) : p.trace = (p.rank : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.natCast_re, traceR] using (rank_proj_trace p hp.1 hp.2).symm
  · simpa only [Complex.natCast_im] using psd_trace_im hp.posSemidef

theorem decay_trace_zero (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i : Fin D.kept ⊕ Fin D.discarded)
    (hP : D.block i ≠ 0) (Y : M) (hL : D.block i * Y = Y) (hR : Y * D.block i = Y)
    (hTr : Y.trace = 0) (N : ℕ) :
    ‖(transition D.units ^ N) Y‖ ^ 2 ≤ (1 - gap) ^ N * ‖Y‖ ^ 2 := by
  have hd : (0 : ℝ) < Fintype.card d := by positivity
  have hVanishing (X : M) (hLX : D.block i * X = X) (hRX : X * D.block i = X)
      (hTX : X.trace = 0) :
      gap * ‖X‖ ^ 2 ≤ energy D.units X / (4 * (Fintype.card (k × Bool) : ℝ)) := by
    have h := D.scalar_gap i hP X hLX hRX
    simp only [hTX, zero_div, zero_smul, sub_zero] at h
    unfold normalizedEnergy denom at h
    have he : 0 < 4 * (Fintype.card (k × Bool) : ℝ) := by positivity
    apply (le_div_iff₀ he).mpr
    calc
      _ = gap * (‖X‖ ^ 2 / Fintype.card d) * (4 * (Fintype.card (k × Bool) : ℝ) *
          Fintype.card d) := by field_simp
      _ ≤ energy D.units X := (le_div_iff₀ (mul_pos he hd)).mp h
  induction N with
  | zero => simp
  | succ N ih =>
    let X := (transition D.units ^ N) Y
    have hLX : D.block i * X = X := by
      simp only [X, ← power_left_reduce D.units _ (D.block_projection i).1
        (fun j => D.reduce j i), hL]
    have hRX : X * D.block i = X := by
      simp only [X, ← power_right_reduce D.units _ (D.block_projection i).1
        (fun j => D.reduce j i), hR]
    have hTX : X.trace = 0 := by simp only [X, smoothing_trace, hTr]
    have hX : (transition D.units ^ (N + 1)) Y = transition D.units X := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hX, pow_succ' (1 - gap) N]
    calc
      ‖transition D.units X‖ ^ 2 ≤
          ‖X‖ ^ 2 - energy D.units X / (4 * (Fintype.card (k × Bool) : ℝ)) :=
        transition_decay D.units X
      _ ≤ (1 - gap) * ‖X‖ ^ 2 := by linarith only [hVanishing X hLX hRX hTX]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hgap)

theorem scalar_diagonal_power (U : k → unitary M) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i : Fin D.kept ⊕ Fin D.discarded)
    (hP : D.block i ≠ 0) (X : M) (hL : D.block i * X = X) (hR : X * D.block i = X)
    (N : ℕ) :
    ‖(transition D.units ^ N) X - (X.trace / (D.block i).rank) • D.block i‖ ^ 2 ≤
      (1 - gap) ^ N * ‖X - (X.trace / (D.block i).rank) • D.block i‖ ^ 2 := by
  let p := D.block i
  let a : ℂ := X.trace / p.rank
  let Y := X - a • p
  have hp : IsProj p := D.block_projection i
  have hp' : (p.rank : ℂ) ≠ 0 := by
    have ht := ALTMaximalBadFamily.trace_ge_one ⟨hp.1, hp.2⟩ hP
    change 1 ≤ traceR p at ht
    rw [← rank_proj_trace p hp.1 hp.2] at ht
    exact_mod_cast (show p.rank ≠ 0 by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le ht)))
  have hYTr : Y.trace = 0 := by
    unfold Y
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_rank_of_proj p hp]
    simp only [a, smul_eq_mul, div_mul_cancel₀ _ hp', sub_self]
  have hYL : p * Y = Y := by rw [Matrix.mul_sub, Matrix.mul_smul, hp.2, hL]
  have hYR : Y * p = Y := by rw [Matrix.sub_mul, Matrix.smul_mul, hp.2, hR]
  have he : (transition D.units ^ N) Y = (transition D.units ^ N) X - a • p := by
    rw [map_sub, map_smul, power_fixes_corner _ _ hp.1 (fun j => D.reduce j i)]
  have h := decay_trace_zero U gap edit hgap D i hP Y hYL hYR hYTr N
  rw [he] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.ALTDiagonalPowerDecay
