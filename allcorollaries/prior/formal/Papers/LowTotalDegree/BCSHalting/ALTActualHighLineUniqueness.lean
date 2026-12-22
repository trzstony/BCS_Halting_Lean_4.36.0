module

public import Papers.LowTotalDegree.BCSHalting.ALTRectangularOverlapEvidence
public import Papers.LowTotalDegree.BCSHalting.ALTActualHighEnergy
public import Papers.LowTotalDegree.BCSHalting.ALTActualDiagonalDefect
public import Papers.LowTotalDegree.BCSHalting.ALTActualAllBadEdges
public import Papers.LowTotalDegree.BCSHalting.ALTBoundedScalarPinch
import Mathlib.Tactic

/-! The uniqueness contradiction of ALT (5.2). Orthogonal high
eigenmatrices have nearly traceless rounded products, while source
overlap forces those products to have positive Hilbert--Schmidt mass. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualHighLineUniqueness

open Matrix Round ALTRectangularOverlapEvidence ALTActualHighEnergy ALTActualPowerProductEnergy
open ALTFiniteExpandingPartition ALTActualDiagonalDefect ALTActualAllBadEdges ALTMatrixSmoothing
open ALTProjectionThreshold ALTBoundedScalarPinch EffectiveConjugationError ALTContractionLift
open ALTSignedMatrixFamily
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
local notation "Mat" => Matrix d d ℂ

omit [Nonempty d] in
theorem scalar_trace_part_norm (q Y : Mat) (hq : IsProj q) (ht : 0 < q.rank) :
    ‖(Y.trace / q.rank) • q‖ = ‖Y.trace‖ / √(q.rank : ℝ) := by
  have hQ : ‖q‖ = √(q.rank : ℝ) := by
    rw [← norm_proj_sq q hq, Real.sqrt_sq (norm_nonneg _)]
  have ht' : (0 : ℝ) < q.rank := by exact_mod_cast ht
  rw [norm_smul, norm_div, Complex.norm_natCast, hQ]
  calc
    _ = ‖Y.trace‖ / (√(q.rank : ℝ) * √(q.rank : ℝ)) * √(q.rank : ℝ) := by
      rw [Real.mul_self_sqrt ht'.le]
    _ = _ := by field_simp

omit [Nonempty d] [DecidableEq d] in
theorem rectangular_product_supported (q u z : Mat) (hq : IsProj q)
    (hu : uᴴ * u = q) (hz : zᴴ * z = q) :
    q * (uᴴ * z) = uᴴ * z ∧ (uᴴ * z) * q = uᴴ * z := by
  have hu' := isometry_right_support u q hq hu
  have hz' := isometry_right_support z q hq hz
  have hul : q * uᴴ = uᴴ := by
    simpa only [Matrix.conjTranspose_mul, hq.1] using congrArg Matrix.conjTranspose hu'
  exact ⟨by rw [← Matrix.mul_assoc, hul], by rw [Matrix.mul_assoc, hz']⟩

omit [Nonempty d] in
theorem three_step_norm (Y C T : Mat) :
    ‖Y‖ ≤ ‖Y - C‖ + ‖C - T‖ + ‖T‖ := by
  have hTriangle : ‖Y - T‖ ≤ ‖Y - C‖ + ‖C - T‖ := by
    rw [show Y - T = (Y - C) + (C - T) by abel]
    exact norm_add_le (Y - C) (C - T)
  calc
    ‖Y‖ = ‖(Y - T) + T‖ := by rw [sub_add_cancel]
    _ ≤ ‖Y - T‖ + ‖T‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hTriangle le_rfl

set_option maxHeartbeats 900000 in
-- Elaborate the norm-square estimates in both physical block corners.
theorem rounded_high_line_contradiction (U : k → unitary Mat) (gap edit : ℝ) (hgap : gap ≤ 1)
    (D : ExpandingPartition U gap edit) (i j : Fin D.kept ⊕ Fin D.discarded)
    (hj : D.block j ≠ 0) (N : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4)
    (hDim : (D.block j).rank ≤ (D.block i).rank)
    (hRank : (1 - 3 * ρ) * ((D.block i).rank : ℝ) ≤ (D.block j).rank)
    (a b u z : Mat) (hOrth : (aᴴ * b).trace = 0)
    (ha : ‖a‖ ^ 2 = ((D.block i).rank : ℝ)) (hb : ‖b‖ ^ 2 = ((D.block i).rank : ℝ))
    (hu : uᴴ * u = D.block j) (hz : zᴴ * z = D.block j)
    (hLu : D.block i * u = u) (hLz : D.block i * z = z)
    (hErru : ‖u - a‖ ^ 2 ≤ 6 * ρ * ((D.block i).rank : ℝ))
    (hErrz : ‖z - b‖ ^ 2 ≤ 6 * ρ * ((D.block i).rank : ℝ))
    (lam μ : ℝ) (hLam : 1 - ρ ≤ lam) (hMu : 1 - ρ ≤ μ)
    (hEigA : (transition D.units ^ N) a = lam • a)
    (hEigB : (transition D.units ^ N) b = μ • b) : False := by
  let p := D.block i
  let q := D.block j
  let m : ℝ := p.rank
  let t : ℝ := q.rank
  let r := √ρ
  let s := √m
  let F := transition D.units ^ N
  let Y := uᴴ * z
  have hp : IsProj p := D.block_projection i
  have hq : IsProj q := D.block_projection j
  have ht : 0 < (q.rank : ℝ) := by
    have h := ALTMaximalBadFamily.trace_ge_one ⟨hq.1, hq.2⟩ hj
    exact zero_lt_one.trans_le (h.trans_eq
      (ALTSpectralRankTrace.rank_proj_trace q hq.1 hq.2).symm)
  have htm : t ≤ m := by dsimp [t, m, p, q]; exact_mod_cast hDim
  have hm : 0 < m := ht.trans_le htm
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = ρ := Real.sq_sqrt hρ
  have hs₂ : s ^ 2 = m := Real.sq_sqrt hm.le
  have ht₂ : m / 4 ≤ t := by
    have h' := mul_le_mul_of_nonneg_right (show (1/4 : ℝ) ≤ 1 - 3 * ρ by linarith) hm.le
    change (1 - 3 * ρ) * m ≤ t at hRank
    linarith only [h', hRank]
  have hts : s / 2 ≤ √t := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow, hs₂, Real.sq_sqrt ht.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact ht₂
  have haN : ‖a‖ = s := by
    change ‖a‖ = √m
    change ‖a‖ ^ 2 = m at ha
    rw [← ha, Real.sqrt_sq (norm_nonneg _)]
  have hbN : ‖b‖ = s := by
    change ‖b‖ = √m
    change ‖b‖ ^ 2 = m at hb
    rw [← hb, Real.sqrt_sq (norm_nonneg _)]
  have huN : ‖u‖ ≤ s := by
    apply (sq_le_sq₀ (norm_nonneg _) hs₀).mp
    rw [frobenius_sq_trace, hu, hs₂]
    exact (ALTSpectralRankTrace.rank_proj_trace q hq.1 hq.2).symm.le.trans htm
  have hzN : ‖z‖ ≤ s := by
    apply (sq_le_sq₀ (norm_nonneg _) hs₀).mp
    rw [frobenius_sq_trace, hz, hs₂]
    exact (ALTSpectralRankTrace.rank_proj_trace q hq.1 hq.2).symm.le.trans htm
  have hEU : ‖u - a‖ ≤ 3 * r * s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, hr₂, hs₂]
    exact hErru.trans (by nlinarith only [mul_nonneg hρ hm.le])
  have hEZ : ‖z - b‖ ≤ 3 * r * s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, hr₂, hs₂]
    exact hErrz.trans (by nlinarith only [mul_nonneg hρ hm.le])
  have hTrace : ‖Y.trace‖ ≤ 6 * r * m := by
    have h := almost_orthogonal_trace a b u z hOrth
    change ‖Y.trace‖ ≤ _ at h
    rw [haN] at h
    refine h.trans ?_
    calc
      _ ≤ (3 * r * s) * s + s * (3 * r * s) := add_le_add
        (mul_le_mul hEU hzN (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hEZ hs₀)
      _ = 6 * r * m := by rw [← hs₂]; ring
  have hUC : Contraction u := by
    change (1 - uᴴ * u).PosSemidef
    rw [hu]
    exact hq.one_sub.posSemidef
  have hZC : Contraction z := by
    change (1 - zᴴ * z).PosSemidef
    rw [hz]
    exact hq.one_sub.posSemidef
  have hUAdj : Contraction uᴴ := by
    simpa only [Contraction, Matrix.conjTranspose_conjTranspose] using opposite_contraction u hUC
  have hYnorm : ‖Y‖ ≤ s := (left_contraction uᴴ z hUAdj).trans hzN
  have hEadj : dissipation F uᴴ = dissipation F u := by
    have hDiss : ALTBadRectangleDefect.rInner uᴴ (F uᴴ) =
        ALTBadRectangleDefect.rInner (F u) u := by
      unfold ALTBadRectangleDefect.rInner ALTActualSymmetricPower.traceInner
      rw [Matrix.conjTranspose_conjTranspose]
      change (u * (transition D.units ^ N) uᴴ).trace.re = ((F u)ᴴ * u).trace.re
      rw [power_adj, Matrix.trace_mul_comm]
    rw [dissipation, dissipation, Matrix.frobenius_norm_conjTranspose, hDiss, rInner_symm]
  have hUE : √(dissipation F u) ≤ 7 * r * s := by
    have h := polar_high_energy D.units N a u lam ρ hρ hLam hEigA
    rw [haN] at h
    calc
      _ ≤ _ := h
      _ ≤ r * s + 2 * (3 * r * s) := add_le_add le_rfl (mul_le_mul
        (by rw [Real.sqrt_le_iff]; norm_num) hEU (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hZE : √(dissipation F z) ≤ 7 * r * s := by
    have h := polar_high_energy D.units N b z μ ρ hρ hMu hEigB
    rw [hbN] at h
    calc
      _ ≤ _ := h
      _ ≤ r * s + 2 * (3 * r * s) := add_le_add le_rfl (mul_le_mul
        (by rw [Real.sqrt_le_iff]; norm_num) hEZ (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hProd : ‖F Y - Y‖ ≤ 28 * r * s := by
    have h := actual_power_product_residual D.units N uᴴ z hUAdj hZC
    change ‖F Y - Y‖ ≤ √2 * (√(dissipation F uᴴ) + √(dissipation F z)) at h
    rw [hEadj] at h
    refine h.trans ?_
    calc
      _ ≤ 2 * (7 * r * s + 7 * r * s) := mul_le_mul
        (by rw [Real.sqrt_le_iff]; norm_num) (add_le_add hUE hZE) (by positivity) (by norm_num)
      _ = _ := by ring
  have hYsup := rectangular_product_supported q u z hq hu hz
  have hScalar : ‖F Y - (Y.trace / q.rank) • q‖ ≤ r * s := by
    have h := scalar_operator_decay U gap edit hgap D j hj Y hYsup.1 hYsup.2 N
    have hρr : ρ ≤ r := by
      have hr' : r ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩)
      nlinarith only [hr₂, mul_nonneg hr₀ (sub_nonneg.mpr hr')]
    have hρ₄ : ρ ^ 4 ≤ r := by
      exact ((show ρ ^ 4 ≤ ρ from by
        simpa only [pow_one] using pow_le_pow_of_le_one hρ (show ρ ≤ 1 by linarith)
          (show (1 : ℕ) ≤ 4 by decide))).trans hρr
    exact h.trans (mul_le_mul (hσ.trans hρ₄) hYnorm (norm_nonneg _) hr₀)
  have hTrN : ‖(Y.trace / q.rank) • q‖ ≤ 12 * r * s := by
    rw [scalar_trace_part_norm q Y hq (by exact_mod_cast ht)]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr ht)).mpr
    calc
      _ ≤ 6 * r * m := hTrace
      _ = (12 * r * s) * (s / 2) := by rw [← hs₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hts (by positivity)
  let T : Mat := (Y.trace / q.rank) • q
  have hScalar' : ‖F Y - T‖ ≤ r * s := hScalar
  have hTrN' : ‖T‖ ≤ 12 * r * s := hTrN
  have hProd' : ‖Y - F Y‖ ≤ 28 * r * s := (norm_sub_rev _ _).trans_le hProd
  have hUpper : ‖Y‖ ≤ 41 * r * s := by
    calc
      ‖Y‖ ≤ ‖Y - F Y‖ + ‖F Y - T‖ + ‖T‖ := three_step_norm Y (F Y) T
      _ ≤ (28 * r * s + r * s) + 12 * r * s := add_le_add (add_le_add hProd' hScalar') hTrN'
      _ = _ := by ring
  have hLower := isometry_product_overlap p q u z hp hq hu hz hLu hLz
  have hUpper' := pow_le_pow_left₀ (norm_nonneg _) hUpper 2
  rw [mul_pow, mul_pow, hr₂, hs₂] at hUpper'
  have hBudget : (1 - 6 * ρ) * m ≤ 41 ^ 2 * ρ * m := by
    change 2 * t - m ≤ ‖Y‖ ^ 2 at hLower
    change (1 - 3 * ρ) * m ≤ t at hRank
    linarith only [hLower, hUpper', hRank]
  have hRatio : 1 - 6 * ρ ≤ 41 ^ 2 * ρ := le_of_mul_le_mul_right hBudget hm
  nlinarith only [hRatio, hSmall]

end Papers.LowTotalDegree.BCSHalting.ALTActualHighLineUniqueness
