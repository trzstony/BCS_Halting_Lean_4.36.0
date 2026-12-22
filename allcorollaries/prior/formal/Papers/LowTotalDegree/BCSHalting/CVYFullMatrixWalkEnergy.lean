module

public import Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkAverages
public import Papers.LowTotalDegree.BCSHalting.CVYFullLocalEnergy
import Mathlib.Tactic

/-! The actual lazy matrix-list walk: its energy bounds the norm drop,
the variance controls mean transfer, and all list averages are uniform. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkEnergy

open Matrix Finset Cslib CVYFullMatrixPoincare CVYFullMatrixWalkAverages
open CVYFullLocalEnergy PolarCornerError
open scoped BigOperators Matrix.Norms.Frobenius ComplexOrder

variable {n I K : Type} [Fintype n] [DecidableEq n] [Fintype I] [Nonempty I]
variable [Fintype K] [Nonempty K]
local notation "M" => Matrix n n ℂ

def pair (X Y : M) : ℝ := (Xᴴ * Y).trace.re

def mid (X Y : M) : M := (1 / 2 : ℝ) • (X + Y)

def mix (R : RotationMap I K) (V X : I → M) (i : I) : M :=
  mid (walk R X i) (localMap (V i) (X i))

def step (R : RotationMap I K) (V X : I → M) (i : I) : M := mid (X i) (mix R V X i)

def mass (X : I → M) : ℝ := 𝔼 i, ‖X i‖ ^ 2

def variance (X : I → M) : ℝ := 𝔼 i, ‖X i - mean X‖ ^ 2

def walkEnergy (R : RotationMap I K) (V X : I → M) : ℝ :=
  𝔼 i, pair (X i) (X i - step R V X i)

def graphEnergy (R : RotationMap I K) (X : I → M) : ℝ :=
  𝔼 i, pair (X i) (X i - walk R X i)

def meanLocalEnergy (V X : I → M) : ℝ := 𝔼 i, localEnergy (V i) (X i)

omit [DecidableEq n] [Fintype I] [Nonempty I] [Nonempty K] in
theorem step_apply (R : RotationMap I K) (V X : I → M) (i : I) :
    step R V X i = (1 / 2 : ℝ) • X i + (1 / 4 : ℝ) • walk R X i +
      (1 / 4 : ℝ) • localMap (V i) (X i) := by
  unfold step mix mid
  module

omit [DecidableEq n] in
theorem pair_symm (X Y : M) : pair X Y = pair Y X := by
  have hh : (Xᴴ * Y)ᴴ = Yᴴ * X := by rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
  rw [pair, pair, ← hh, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem mid_sq_norm (X Y : M) :
    ‖mid X Y‖ ^ 2 = (‖X‖ ^ 2 + 2 * pair X Y + ‖Y‖ ^ 2) / 4 := by
  have h := square_difference X (-Y)
  rw [sub_neg_eq_add, norm_neg, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.trace_neg, Complex.neg_re] at h
  change ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * (-pair Y X) at h
  rw [pair_symm Y X] at h
  rw [mid, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  nlinarith only [h]

theorem mid_sq_convex (X Y : M) : ‖mid X Y‖ ^ 2 ≤ (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 := by
  rw [mid_sq_norm]
  have h := (le_abs_self _).trans (re_trace_mul_abs_le X Y)
  change pair X Y ≤ ‖X‖ * ‖Y‖ at h
  nlinarith only [h, sq_nonneg (‖X‖ - ‖Y‖)]

theorem point_drop (X Y : M) :
    pair X (X - mid X Y) + ‖mid X Y‖ ^ 2 = (3 * ‖X‖ ^ 2 + ‖Y‖ ^ 2) / 4 := by
  rw [mid_sq_norm]
  simp only [mid, pair, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re,
    smul_eq_mul, ← norm_sq_gram]
  ring

omit [DecidableEq n] [Nonempty I] [Nonempty K] in
theorem energy_split (R : RotationMap I K) (V X : I → M) :
    walkEnergy R V X = (graphEnergy R X + meanLocalEnergy V X) / 4 := by
  have ht (i : I) : pair (X i) (X i - step R V X i) =
      (pair (X i) (X i - walk R X i) + localEnergy (V i) (X i)) / 4 := by
    simp only [step_apply, pair, localEnergy, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re,
      Complex.smul_re, smul_eq_mul]
    ring
  simp only [walkEnergy, graphEnergy, meanLocalEnergy, ht, ← expect_div, expect_add_distrib]

omit [Nonempty I] [Nonempty K] in
omit [Nonempty I] [Nonempty K] in
theorem mix_mass_le (R : RotationMap I K) (V X : I → M)
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef) :
    mass (mix R V X) ≤ mass X := by
  have hM := walk_sq_contraction R X
  have hLocal : (𝔼 i, ‖localMap (V i) (X i)‖ ^ 2) ≤ mass X :=
    Finset.expect_le_expect fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (localMap_contraction _ _ (hL i) (hR i))
  calc
    _ ≤ 𝔼 i, (‖walk R X i‖ ^ 2 + ‖localMap (V i) (X i)‖ ^ 2) / 2 :=
      Finset.expect_le_expect fun i _ => mid_sq_convex _ _
    _ = ((𝔼 i, ‖walk R X i‖ ^ 2) + (𝔼 i, ‖localMap (V i) (X i)‖ ^ 2)) / 2 := by
      rw [← expect_div, expect_add_distrib]
    _ ≤ _ := by
      change _ ≤ 𝔼 i, ‖X i‖ ^ 2 at hLocal
      change _ ≤ 𝔼 i, ‖X i‖ ^ 2
      linarith only [hM, hLocal]

omit [Nonempty I] [Nonempty K] in
theorem walk_energy_le_drop (R : RotationMap I K) (V X : I → M)
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef) :
    walkEnergy R V X ≤ mass X - mass (step R V X) := by
  have hEq : walkEnergy R V X + mass (step R V X) = (3 * mass X + mass (mix R V X)) / 4 := by
    unfold walkEnergy mass
    rw [← expect_add_distrib]
    change (𝔼 i, (pair (X i) (X i - mid (X i) (mix R V X i)) +
      ‖mid (X i) (mix R V X i)‖ ^ 2)) = _
    simp_rw [point_drop]
    rw [← expect_div, expect_add_distrib, ← mul_expect]
  linarith only [hEq, mix_mass_le R V X hL hR]

theorem walk_mean_energy (R : RotationMap I K) (V X : I → M) (g : ℝ)
    (hg : 0 < g) (hGap : R.spectralExpansion ≤ 1 - g)
    (hL : ∀ i, (1 - (V i)ᴴ * V i).PosSemidef) (hR : ∀ i, (1 - V i * (V i)ᴴ).PosSemidef) :
    variance X ≤ 4 * walkEnergy R V X / g ∧
      meanLocalEnergy V (fun _ => mean X) ≤ 8 * walkEnergy R V X + 4 * variance X := by
  have hgE : g * variance X ≤ graphEnergy R X := matrix_poincare R g hGap X
  have hVar : 0 ≤ variance X := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hGP : 0 ≤ graphEnergy R X := (mul_nonneg hg.le hVar).trans hgE
  have hLP : 0 ≤ meanLocalEnergy V X := Finset.expect_nonneg fun i _ =>
    (localEnergy_bounds _ _ (hL i) (hR i)).1
  have hS := energy_split R V X
  constructor
  · apply (le_div_iff₀ hg).mpr
    linarith only [hgE, hLP, hS]
  · have hh (i : I) : localEnergy (V i) (mean X) ≤
        2 * localEnergy (V i) (X i) + 4 * ‖X i - mean X‖ ^ 2 := by
      have h := localEnergy_add_le (V i) (X i) (mean X - X i) (hL i) (hR i)
      rw [show X i + (mean X - X i) = mean X by abel] at h
      have h' := (localEnergy_bounds (V i) (mean X - X i) (hL i) (hR i)).2
      rw [norm_sub_rev] at h'
      linarith only [h, h']
    have hMean : meanLocalEnergy V (fun _ => mean X) ≤
        2 * meanLocalEnergy V X + 4 * variance X := by
      simpa only [meanLocalEnergy, variance, expect_add_distrib, ← mul_expect] using
        (Finset.expect_le_expect (s := Finset.univ) fun i _ => hh i)
    linarith only [hS, hGP, hMean]

end Papers.LowTotalDegree.BCSHalting.CVYFullMatrixWalkEnergy
