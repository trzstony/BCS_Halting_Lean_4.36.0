module

public import Papers.LowTotalDegree.BCSHalting.ALTActualCleanRectangle
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralResidualLine
import Mathlib.Tactic

/-! Actual cleaned high rectangle: a supported nonzero physical matrix
with small relative smoothing residual replaces the high eigenline
without choosing a phase. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTActualResidualLine

open Matrix ALTMatrixHilbert ALTMatrixNormalLine ALTMatrixRectangleApproximation
open ALTActualCleanRectangle ALTActualRectangleSpectrum ALTActualBadBlockDeletion
open ALTMatrixSmoothing ALTFiniteExpandingPartition ALTSpectralResidualLine
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {d : Type} [Fintype d]
local notation "M" => Matrix d d ℂ

theorem normalized_residual (F : M →ₗ[ℂ] M) (W : M) (hW : W ≠ 0) (η : ℝ)
    (h : ‖F W - W‖ ≤ η * ‖W‖) : ‖F (normed W) - normed W‖ ≤ η := by
  have hW' : 0 < ‖W‖ := norm_pos_iff.mpr hW
  rw [normed, map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hW'.le]
  calc
    _ ≤ ‖W‖⁻¹ * (η * ‖W‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hW'.le)
    _ = _ := by field_simp

theorem matrix_bound_by_residual (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    {I : Type} [Fintype I] (b : OrthonormalBasis I ℂ (rectangle P Q)) (lam : I → ℝ)
    (he : ∀ l, F (coord.symm (b l).val) = (lam l : ℂ) • coord.symm (b l).val)
    (ρ η : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (a : I)
    (hHigh : ‖(lam a : ℂ) - 1‖ ≤ ρ) (hLow : ∀ l, l ≠ a → |lam l| ≤ ρ)
    (W X : M) (hW : W ∈ supported P Q) (hw : W ≠ 0)
    (hResidual : ‖F W - W‖ ≤ η * ‖W‖) (hX : X ∈ supported P Q) :
    ‖F X - ((Wᴴ * X).trace / (Wᴴ * W).trace) • W‖ ≤ (ρ + η / (1 - ρ)) * ‖X‖ := by
  let V := normed W
  let v := pack P Q V (normed_supported P Q W hW)
  let x := pack P Q X hX
  let G := rectangleMap P Q F hF
  have hv : ‖v‖ = 1 := (norm_pack P Q V _).trans (normed_unit W hw)
  have hr : ‖G v - v‖ ≤ η := by
    change ‖coord (F (coord.symm (coord V))) - coord V‖ ≤ η
    rw [LinearEquiv.symm_apply_apply, ← map_sub, norm_coord]
    exact normalized_residual F W hw η hResidual
  have h :=
    bound_line_by_residual b G (fun l => (lam l : ℂ)) (eigenpack P Q F hF b lam he)
      a ρ η hρ hρ' hHigh (fun l hl => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hLow l hl) v hv hr x
  change ‖coord (F (coord.symm (coord X))) - ⟪coord V, coord X⟫_ℂ • coord V‖ ≤
    (ρ + η / (1 - ρ)) * ‖coord X‖ at h
  rw [LinearEquiv.symm_apply_apply, inner_coord, ← map_smul, ← map_sub, norm_coord, norm_coord] at h
  change ‖F X - ((normed W)ᴴ * X).trace • normed W‖ ≤ _ at h
  rwa [normed_line] at h

variable {k : Type} [DecidableEq d] [Nonempty d] [Fintype k] [Nonempty k]
variable (U : k → unitary (Matrix d d ℂ)) (gap edit : ℝ) (D : ExpandingPartition U gap edit)
variable (N : ℕ) (i j : Fin D.kept ⊕ Fin D.discarded)
local notation "T" => transition D.units ^ N

theorem actual_same_class_rectangle (hgap : gap ≤ 1) (hi : D.block i ≠ 0) (hj : D.block j ≠ 0)
    (ρ η : ℝ) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ 1 / 4096)
    (hσ : Real.sqrt ((1 - gap) ^ N) ≤ ρ ^ 4) (hij : i ≠ j)
    (hClean : ¬ BadEigenvalue U gap edit D N ρ i j)
    (hHigh : HasHighLine U gap edit D N i j ρ)
    (W X : M) (hW : W ∈ supported (D.block i) (D.block j)) (hw : W ≠ 0)
    (hResidual : ‖T W - W‖ ≤ η * ‖W‖) (hX : X ∈ supported (D.block i) (D.block j)) :
    ‖T X - ((Wᴴ * X).trace / (Wᴴ * W).trace) • W‖ ≤ (ρ + η / (1 - ρ)) * ‖X‖ := by
  obtain ⟨b, lam, a, he, hH, hL⟩ :=
    single_high_basis U gap edit D N i j hgap hi hj ρ hρ hSmall hσ hij hClean hHigh
  exact matrix_bound_by_residual _ _ T (power_supported U gap edit D N i j) b lam he
    ρ η hρ (by linarith) a hH hL W X hW hw hResidual hX

end Papers.LowTotalDegree.BCSHalting.ALTActualResidualLine
