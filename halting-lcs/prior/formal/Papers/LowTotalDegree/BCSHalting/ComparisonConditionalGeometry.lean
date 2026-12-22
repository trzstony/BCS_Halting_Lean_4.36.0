module

public import Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection
public import Papers.LowTotalDegree.BCSHalting.ComparisonGapScalars
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The finite-law conditional projection argument from the comparison bound. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection

open Finset
open scoped InnerProductSpace

variable {Ω K H : Type*} [Fintype Ω] [DecidableEq K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def embed (p : Ω → ℝ) (U : Ω → H) : PiLp 2 (fun _ : Ω => H) :=
  WithLp.toLp 2 (fun x => Real.sqrt (p x) • U x)

omit [DecidableEq K] in
omit [Fintype Ω] in
theorem embed_sub (p : Ω → ℝ) (U V : Ω → H) :
    embed p (fun x => U x - V x) = embed p U - embed p V := by
  apply WithLp.ofLp_injective
  funext x
  exact smul_sub _ _ _

omit [DecidableEq K] in
theorem embed_inner (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (U V : Ω → H) :
    ⟪embed p U, embed p V⟫_ℝ = ∑ x, p x * ⟪U x, V x⟫_ℝ := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro x _
  change ⟪Real.sqrt (p x) • U x, Real.sqrt (p x) • V x⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (hp x)]

omit [DecidableEq K] in
theorem embed_norm_sq (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (U : Ω → H) :
    ‖embed p U‖ ^ 2 = ∑ x, p x * ‖U x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, embed_inner p hp]
  simp only [real_inner_self_eq_norm_sq]

theorem mean_sub (p : Ω → ℝ) (key : Ω → K) (U V : Ω → H) (k : K) :
    mean p key (fun x => U x - V x) k = mean p key U k - mean p key V k := by
  simp only [mean, smul_sub, Finset.sum_sub_distrib]

/-- The two residual estimates used in the manuscript, for the actual finite
row law. U and the revealed-data observable Z have unit weighted norm. -/
theorem comparison_projection_estimates
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (key : Ω → K)
    (U W : Ω → H) (Z : K → H) (u d w τ : ℝ)
    (hU : (∑ x, p x * ‖U x‖ ^ 2) = 1)
    (hZ : (∑ x, p x * ‖Z (key x)‖ ^ 2) = 1)
    (hu : (∑ x, p x * ⟪U x, Z (key x)⟫_ℝ) = u)
    (hd : (∑ x, p x * ⟪U x, W x⟫_ℝ) = d)
    (hw : (∑ x, p x * ‖W x‖ ^ 2) = w)
    (hw₁ : w ≤ 1) (hq : 3 * u ^ 2 - 1 ≤ 2 * d)
    (hτ : (∑ x, p x * ⟪mean p key U (key x), W x⟫_ℝ) ≤ τ) :
    d ≤ τ + (1 + Real.sqrt 3) * (1 - u ^ 2) ∧
      d ≤ τ + Real.sqrt ((1 - u ^ 2) * w) ∧ u ^ 2 ≤ 1 ∧ 0 ≤ w := by
  let E (f : Ω → H) := embed p f
  let P (f : Ω → H) := E (fun x => mean p key f (key x))
  let R (f : Ω → H) := E (fun x => f x - mean p key f (key x))
  have hR (f : Ω → H) : R f = E f - P f := embed_sub _ _ _
  have hR_sub : R (fun x => W x - U x) = R W - R U := by
    simp only [hR, E, P, embed_sub, mean_sub]
    abel
  have hpyth (f : Ω → H) : ‖E f‖ ^ 2 = ‖R f‖ ^ 2 + ‖P f‖ ^ 2 := by
    simp only [E, R, P, embed_norm_sq p hp]
    exact pythagoras p hp key f
  have hC (f : Ω → H) : ‖R f‖ ≤ ‖E f‖ := by
    have he := hpyth f
    nlinarith [norm_nonneg (R f), norm_nonneg (E f), sq_nonneg (‖P f‖)]
  have hu' : ⟪P U, E (fun x => Z (key x))⟫_ℝ = u := by
    have ho := residual_orthogonal p hp key U Z
    rw [← embed_inner p hp] at ho
    change ⟪R U, E (fun x => Z (key x))⟫_ℝ = 0 at ho
    rw [hR, inner_sub_left] at ho
    rw [embed_inner p hp] at ho
    linarith only [ho, hu]
  have hUn : ‖E U‖ ^ 2 = 1 := (embed_norm_sq p hp U).trans hU
  have hZn : ‖E (fun x => Z (key x))‖ = 1 := by
    have hh := (embed_norm_sq p hp (fun x => Z (key x))).trans hZ
    nlinarith [norm_nonneg (E (fun x => Z (key x)))]
  have hWn : ‖E W‖ ^ 2 = w := (embed_norm_sq p hp W).trans hw
  have hw₀ : 0 ≤ w := hWn ▸ sq_nonneg _
  have hPU : u ^ 2 ≤ ‖P U‖^2 := by
    have hc := abs_real_inner_le_norm (P U) (E (fun x => Z (key x)))
    rw [hu', hZn, mul_one] at hc
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hc 2
  have hrU : ‖R U‖ ^ 2 ≤ 1 - u ^ 2 := by linarith only [hPU, hpyth U, hUn]
  have hu₀ : 0 ≤ 1 - u ^ 2 := (sq_nonneg _).trans hrU
  have hrUs : ‖R U‖ ≤ Real.sqrt (1 - u ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (R U))]
    exact Real.sqrt_le_sqrt hrU
  have hn : ‖E (fun x => W x - U x)‖ ^ 2 ≤ 3 * (1 - u ^ 2) := by
    change ‖embed p (fun x => W x - U x)‖ ^ 2 ≤ _
    rw [embed_sub, norm_sub_sq_real, real_inner_comm, embed_inner p hp, hd]
    change ‖E W‖ ^ 2 - 2 * d + ‖E U‖ ^ 2 ≤ _
    have hu' := hUn
    linarith only [hWn, hu', hw₁, hq]
  have hWdiff : ‖R W - R U‖ ≤ Real.sqrt 3 * Real.sqrt (1 - u ^ 2) := by
    rw [← hR_sub, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact (hC _).trans (by
      rw [← Real.sqrt_sq (norm_nonneg (E (fun x => W x - U x)))]
      exact Real.sqrt_le_sqrt hn)
  have hrW : ‖R W‖ ≤ (1 + Real.sqrt 3) * Real.sqrt (1 - u ^ 2) := by
    calc
      _ = ‖(R W - R U) + R U‖ := by rw [sub_add_cancel]
      _ ≤ ‖R W - R U‖ + ‖R U‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith only [hWdiff, hrUs]
  have hρ : d ≤ τ + ‖R U‖ * ‖R W‖ := by
    have horth := residual_orthogonal p hp key U (mean p key W)
    rw [← embed_inner p hp] at horth
    change ⟪R U, P W⟫_ℝ = 0 at horth
    have he : ⟪R U, R W⟫_ℝ = d - ⟪P U, E W⟫_ℝ := by
      rw [hR W, inner_sub_right, horth, sub_zero, hR U, inner_sub_left]
      rw [embed_inner p hp, hd]
    have hτ' : ⟪P U, E W⟫_ℝ ≤ τ := by
      change ⟪embed p _, embed p _⟫_ℝ ≤ _
      rwa [embed_inner p hp]
    have hh := real_inner_le_norm (R U) (R W)
    linarith only [he, hτ', hh]
  have hrW₀ : ‖R W‖ ≤ Real.sqrt w := by
    rw [← hWn, Real.sqrt_sq (norm_nonneg (E W))]
    exact hC W
  have hlast₁ := mul_le_mul hrUs hrW (norm_nonneg _) (Real.sqrt_nonneg _)
  have hlast₂ := mul_le_mul hrUs hrW₀ (norm_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_, ?_, by linarith only [hu₀], hw₀⟩
  · have he : Real.sqrt (1 - u ^ 2) * ((1 + Real.sqrt 3) * Real.sqrt (1 - u ^ 2)) =
        (1 + Real.sqrt 3) * (1 - u ^ 2) := by
      rw [mul_left_comm, Real.mul_self_sqrt hu₀]
    rw [he] at hlast₁
    linarith only [hρ, hlast₁]
  · rw [← Real.sqrt_mul hu₀] at hlast₂
    linarith only [hρ, hlast₂]

/-- The final two comparison estimates once the parity moment and the
three positional Fourier bounds are identified in the finite row law. -/
theorem comparison_from_row_moments
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (key : Ω → K)
    (U W : Ω → H) (Z : K → H) (ζ u d w τ : ℝ)
    (hU : (∑ x, p x * ‖U x‖ ^ 2) = 1)
    (hZ : (∑ x, p x * ‖Z (key x)‖ ^ 2) = 1)
    (hu : (∑ x, p x * ⟪U x, Z (key x)⟫_ℝ) = u)
    (hd : (∑ x, p x * ⟪U x, W x⟫_ℝ) = d)
    (hw : (∑ x, p x * ‖W x‖ ^ 2) = w)
    (hw₁ : w ≤ 1) (hq : 3 * u ^ 2 - 1 ≤ 2 * d)
    (hτ : (∑ x, p x * ⟪mean p key U (key x), W x⟫_ℝ) ≤ τ)
    (hm : 64 * w ≤ 277 - 363 * u + 150 * d) (hζ : u = 1 - 2 * ζ) :
    1 - τ ≤ (10 + 4 * Real.sqrt 3) * ζ ∧
      2455 * u ^ 2 + 3267 * u - 4378 ≤ 1920 * τ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ :=
    comparison_projection_estimates p hp key U W Z u d w τ hU hZ hu hd hw hw₁ hq hτ
  exact ⟨ComparisonGapScalars.first_comparison_bound ζ u d τ hζ hq h₀,
    ComparisonGapScalars.comparison_moment_bound u d w τ h₂ h₃ hq hm h₁⟩

end Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection
