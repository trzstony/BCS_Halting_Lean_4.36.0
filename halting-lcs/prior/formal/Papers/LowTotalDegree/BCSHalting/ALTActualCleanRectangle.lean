module

public import Papers.LowTotalDegree.BCSHalting.ALTActualRectangleSpectrum
public import Papers.LowTotalDegree.BCSHalting.ALTActualHighLineBoth
import Mathlib.Tactic

/-! A surviving off-diagonal rectangle has a small operator or a unique high line. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualCleanRectangle

open Matrix ALTMatrixHilbert ALTMatrixSmoothing ALTActualBadBlockDeletion
open ALTActualRectangleSpectrum ALTActualHighLineBoth ALTFiniteExpandingPartition
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (N : ℕ) (i j : Fin D.kept ⊕ Fin D.discarded)
local notation "M" => Matrix d d ℂ
local notation "R" => rectangle (D.block i) (D.block j)
local notation "T" => transition D.units ^ N
local notation "I" => Fin (Module.finrank ℂ R)

theorem single_high_basis (hgap : gap ≤ 1) (hi : D.block i ≠ 0) (hj : D.block j ≠ 0)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hij : i ≠ j)
    (hClean : ¬ BadEigenvalue U gap edit D N ρ i j)
    (hHigh : HasHighLine U gap edit D N i j ρ) :
    ∃ b : OrthonormalBasis I ℂ R, ∃ lam : I → ℝ, ∃ a : I,
      (∀ l, T (coord.symm (b l).val) = (lam l : ℂ) • coord.symm (b l).val) ∧
        ‖(lam a : ℂ) - 1‖ ≤ ρ ∧ ∀ l, l ≠ a → |lam l| ≤ ρ := by
  classical
  obtain ⟨b, lam, he, hCases⟩ := rectangle_basis_rank_case U gap edit D N i j ρ hij hClean
  obtain ⟨X, hX, hXn, x, hx, hXe⟩ := hHigh
  have hSome : ∃ a, 1 - ρ ≤ lam a := by
    by_contra hn
    push Not at hn
    have hLow : ∀ l, |lam l| ≤ ρ :=
      fun l => (hCases l).resolve_right (fun h => (not_le_of_gt (hn l)) h.1)
    have h := ALTMatrixRectangleApproximation.bound_low _ _ T
      (power_supported U gap edit D N i j) b lam he ρ hρ hLow X hX
    rw [hXe, norm_smul, Complex.norm_real, Real.norm_eq_abs, hXn, mul_one, mul_one] at h
    linarith only [h, le_abs_self x, hx, hSmall]
  obtain ⟨a, ha⟩ := hSome
  have hNorm (l : I) := matrix_eigenvector_norm (D.block i) (D.block j) b l
  have hSupp (l : I) : coord.symm (b l).val ∈ supported (D.block i) (D.block j) := (b l).property
  have hNe : coord.symm (b a).val ≠ 0 := by
    intro h; simpa only [h, norm_zero, zero_ne_one] using hNorm a
  have hA₁ : lam a ≤ 1 := (le_abs_self _).trans (eigenvalue_abs_le_one U gap edit D N
    _ hNe _ (he a))
  refine ⟨b, lam, a, he, ?_, ?_⟩
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro l hla
    apply (hCases l).resolve_right
    rintro ⟨hl, _⟩
    let Y := coord.symm (b a).val
    let Z := coord.symm (b l).val
    have hPair : (Yᴴ * Z).trace = 0 := by
      rw [← inner_coord, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change ⟪b a, b l⟫_ℂ = 0
      rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right hla.symm]
    exact high_unit_orthogonal_impossible U gap edit hgap D i j hi hj N Y Z
      (hSupp a).1 (hSupp a).2 (hSupp l).1 (hSupp l).2 hPair (hNorm a) (hNorm l)
      ρ (lam a) (lam l) hρ hSmall hσ ha hl (he a) (he l)

end Papers.LowTotalDegree.BCSHalting.ALTActualCleanRectangle
