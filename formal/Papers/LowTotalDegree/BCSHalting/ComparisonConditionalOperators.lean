module

public import Papers.LowTotalDegree.BCSHalting.ComparisonParity
public import Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection
import Mathlib.Tactic

/-! Conditioning on variable names uses the actual finite row law. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {Ω K N : Type*} [Fintype Ω] [DecidableEq K]
  [Fintype N] [DecidableEq N]

omit [Fintype N] [DecidableEq N] in
noncomputable def matrixMean (p : Ω → ℝ) (key : Ω → K) (U : Ω → Matrix N N ℂ)
    (k : K) : Matrix N N ℂ :=
  (∑ x ∈ fiber key k, p x)⁻¹ • ∑ x ∈ fiber key k, p x • U x

set_option linter.unusedFintypeInType false in
/-- A conditional mean of Hermitian contractions is a Hermitian contraction.
An empty or zero-mass fiber gives the zero matrix. -/
theorem matrixMean_bounds (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (key : Ω → K) (U : Ω → Matrix N N ℂ)
    (hU : ∀ x, (U x).IsHermitian)
    (hlo : ∀ x, -1 ≤ U x) (hhi : ∀ x, U x ≤ 1) (k : K) :
    (matrixMean p key U k).IsHermitian ∧ -1 ≤ matrixMean p key U k ∧
      matrixMean p key U k ≤ 1 := by
  let s := fiber key k
  let q := ∑ x ∈ s, p x
  have hq : 0 ≤ q := sum_nonneg fun x _ => hp x
  change ((q⁻¹ • ∑ x ∈ s, p x • U x) : Matrix N N ℂ).IsHermitian ∧
    -1 ≤ q⁻¹ • ∑ x ∈ s, p x • U x ∧ q⁻¹ • ∑ x ∈ s, p x • U x ≤ 1
  constructor
  · have hs (x : Ω) : star (U x) = U x := (hU x).eq
    change star (q⁻¹ • ∑ x ∈ s, p x • U x) = _
    simp only [star_smul, star_trivial, star_sum, hs]
  by_cases hz : q = 0
  · simp only [hz, _root_.inv_zero, zero_smul]
    exact ⟨by simpa only [neg_zero] using neg_le_neg (zero_le_one (α := Matrix N N ℂ)),
      zero_le_one⟩
  · have h₀ := smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum (s := s) fun x _ => smul_le_smul_of_nonneg_left (hlo x) (hp x))
      (inv_nonneg.mpr hq)
    have h₁ := smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum (s := s) fun x _ => smul_le_smul_of_nonneg_left (hhi x) (hp x))
      (inv_nonneg.mpr hq)
    rw [← sum_smul] at h₀ h₁
    change q⁻¹ • (q • (-(1 : Matrix N N ℂ))) ≤ _ at h₀
    change _ ≤ q⁻¹ • (q • (1 : Matrix N N ℂ)) at h₁
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at h₀ h₁
    exact ⟨h₀, h₁⟩

/-- A Hermitian operator in the Loewner unit interval has squared effect at most one. -/
theorem adjoint_mul_le_one_of_interval (M : Matrix N N ℂ) (hM : M.IsHermitian)
    (hl : -1 ≤ M) (hu : M ≤ 1) : star M * M ≤ 1 := by
  have hs : IsSelfAdjoint M := hM
  have hslo : ∀ z ∈ spectrum ℝ M, (-1 : ℝ) ≤ z :=
    (algebraMap_le_iff_le_spectrum hs).mp (by simpa only [map_neg, map_one] using hl)
  have hshi : ∀ z ∈ spectrum ℝ M, z ≤ (1 : ℝ) :=
    (le_algebraMap_iff_spectrum_le hs).mp (by simpa only [map_one] using hu)
  have h := (cfc_le_one_iff (fun z : ℝ => z^2) M (by fun_prop) hs).mpr
    (fun z hz => by
      have hp := mul_nonneg (sub_nonneg.mpr (hshi z hz))
        (show 0 ≤ 1+z by linarith [hslo z hz])
      nlinarith only [hp])
  rw [cfc_pow_id M 2 hs, pow_two] at h
  rw [hs.star_eq]
  exact h

set_option linter.unusedFintypeInType false in
/-- This is the admissibility property needed by the positional Fourier proof. -/
theorem matrixMean_contraction (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (key : Ω → K) (U : Ω → Matrix N N ℂ)
    (hU : ∀ x, (U x).IsHermitian)
    (hlo : ∀ x, -1 ≤ U x) (hhi : ∀ x, U x ≤ 1) (k : K) :
    star (matrixMean p key U k) * matrixMean p key U k ≤ 1 := by
  obtain ⟨h, h₁, h₂⟩ := matrixMean_bounds p hp key U hU hlo hhi k
  exact adjoint_mul_le_one_of_interval _ h h₁ h₂

end Papers.LowTotalDegree.BCSHalting.FiniteConditionalProjection
