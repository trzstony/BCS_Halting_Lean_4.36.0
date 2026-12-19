module

public import Papers.LowTotalDegree.BCSHalting.ALTHermitianCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTMatrixSmoothing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Exact order and rank bounds for a positive matrix's positive
spectral threshold projection, used at ALT Lemma 3.3. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralCutOrder

open Matrix ALTHermitianCoarea BaseSchmidtMismatch BaseSpectralLayer
open scoped ComplexOrder MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

omit [Fintype n] in
theorem weight_pos (v : n → ℝ) (h : ∀ i, 0 ≤ v i) : (weight v).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => (Complex.zero_le_real.mpr (h i))

omit [Fintype n] in
theorem weight_sub (v w : n → ℝ) : weight v - weight w = weight (v - w) := by
  simp only [weight, Pi.sub_apply, Complex.ofReal_sub, Matrix.diagonal_sub]

theorem spectralCut_le_scaled (X : Mat) (hX : X.PosSemidef) (s : ℝ) (hs : 0 < s) :
    spectralCut hX.isHermitian s ≤ s⁻¹ • X := by
  let h := hX.isHermitian
  let U := h.eigenvectorUnitary
  let v := h.eigenvalues
  let A := ALTSpectralCoarea.cut v s
  have hDiag : ((s⁻¹ : ℝ) • weight v - weight (bit A)).PosSemidef := by
    have he : (s⁻¹ : ℝ) • weight v = weight (fun i => s⁻¹ * v i) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      unfold weight
      rw [← Matrix.diagonal_smul]
      congr 1
      funext i
      change (↑(s⁻¹) : ℂ) * ↑(v i) = ↑(s⁻¹ * v i)
      exact (Complex.ofReal_mul _ _).symm
    rw [he, weight_sub]
    apply weight_pos
    intro i
    change 0 ≤ s⁻¹ * v i - bit A i
    apply sub_nonneg.mpr
    by_cases hi : s ≤ v i
    · have hj : i ∈ A := by simp [A, ALTSpectralCoarea.cut, hi]
      have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hs.le)
      rw [inv_mul_cancel₀ hs.ne'] at hh
      simpa only [bit, ite_eq_left hj] using hh
    · have hj : i ∉ A := by simp [A, ALTSpectralCoarea.cut, hi]
      simpa only [bit, ite_eq_right hj] using
        mul_nonneg (inv_nonneg.mpr hs.le) (hX.eigenvalues_nonneg i)
  have hS : (basis U ((s⁻¹ : ℝ) • weight v - weight (bit A))).PosSemidef :=
    ALTMatrixSmoothing.conjMap_pos U _ hDiag
  have hE : X = basis U (weight v) := h.spectral_theorem
  have hC : spectralCut h s = basis U (weight (bit A)) := rfl
  apply Matrix.le_iff.mpr
  rw [hC]
  have hMap (Y : Mat) : basis U ((s⁻¹ : ℝ) • Y) = (s⁻¹ : ℝ) • basis U Y := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ALTMatrixSmoothing.conjMap U ((↑(s⁻¹) : ℂ) • Y) =
      (↑(s⁻¹) : ℂ) • ALTMatrixSmoothing.conjMap U Y
    exact (ALTMatrixSmoothing.conjMap U).map_smul _ _
  rw [map_sub, hMap, ← hE] at hS
  exact hS

theorem spectralCut_rank_le (X : Mat) (hX : X.IsHermitian) (s : ℝ) (hs : 0 < s) :
    (spectralCut hX s).rank ≤ X.rank := by
  let U := hX.eigenvectorUnitary
  let v := hX.eigenvalues
  let f (i : n) := if s ≤ v i then (v i)⁻¹ else 0
  have hE : X = basis U (weight v) := hX.spectral_theorem
  have hW : weight (bit (ALTSpectralCoarea.cut v s)) = weight v * weight f := by
    simp only [weight, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : s ≤ v i
    · have hNZ := (hs.trans_le hi).ne'
      simp [ALTSpectralCoarea.cut, bit, f, hi, hNZ]
    · simp [ALTSpectralCoarea.cut, bit, f, hi]
  have hC : spectralCut hX s = basis U (weight (bit (ALTSpectralCoarea.cut v s))) := rfl
  rw [hC, hW, map_mul, ← hE]
  exact Matrix.rank_mul_le_left _ _

end Papers.LowTotalDegree.BCSHalting.ALTSpectralCutOrder
