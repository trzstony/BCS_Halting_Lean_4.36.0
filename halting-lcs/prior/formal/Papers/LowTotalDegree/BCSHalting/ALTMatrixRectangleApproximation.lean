module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixHilbert
public import Papers.LowTotalDegree.BCSHalting.ALTSpectralLineApproximation
import Mathlib.Tactic

/-! Convert the two cleaned spectral cases back to the original matrices. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatrixRectangleApproximation

open Matrix ALTMatrixHilbert ALTSpectralLineApproximation
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {d : Type} [Fintype d]
local notation "M" => Matrix d d ℂ

def pack (P Q X : M) (hX : X ∈ supported P Q) : rectangle P Q :=
  ⟨coord X, by
    change coord.symm (coord X) ∈ supported P Q
    rwa [LinearEquiv.symm_apply_apply]⟩

theorem norm_pack (P Q X : M) (hX : X ∈ supported P Q) : ‖pack P Q X hX‖ = ‖X‖ :=
  norm_coord X

theorem eigenpack (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (rectangle P Q)) (lam : ι → ℝ)
    (he : ∀ i, F (coord.symm (b i).val) = (lam i : ℂ) • coord.symm (b i).val) :
    ∀ i, rectangleMap P Q F hF (b i) = (lam i : ℂ) • b i := by
  intro i
  apply Subtype.ext
  change coord (F (coord.symm (b i).val)) = (lam i : ℂ) • (b i).val
  rw [he, map_smul, LinearEquiv.apply_symm_apply]

theorem bound_low (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (rectangle P Q)) (lam : ι → ℝ)
    (he : ∀ i, F (coord.symm (b i).val) = (lam i : ℂ) • coord.symm (b i).val)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hLow : ∀ i, |lam i| ≤ ρ)
    (X : M) (hX : X ∈ supported P Q) : ‖F X‖ ≤ ρ * ‖X‖ := by
  have h := bound_small b (rectangleMap P Q F hF) (fun i => (lam i : ℂ))
    (eigenpack P Q F hF b lam he) (pack P Q X hX) ρ hρ
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hLow i)
  change ‖coord (F (coord.symm (coord X)))‖ ≤ ρ * ‖coord X‖ at h
  simpa only [LinearEquiv.symm_apply_apply, norm_coord] using h

theorem bound_high (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (rectangle P Q)) (lam : ι → ℝ)
    (he : ∀ i, F (coord.symm (b i).val) = (lam i : ℂ) • coord.symm (b i).val)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (j : ι) (hHigh : ‖(lam j : ℂ) - 1‖ ≤ ρ)
    (hLow : ∀ i, i ≠ j → |lam i| ≤ ρ)
    (V X : M) (hV : V ∈ supported P Q) (hv : ‖V‖ = 1) (hX : X ∈ supported P Q) :
    ‖F X - (Vᴴ * X).trace • V‖ ≤ (ρ + 2 * ‖coord.symm (b j).val - V‖) * ‖X‖ := by
  have h := bound_replaced_line b (rectangleMap P Q F hF) (fun i => (lam i : ℂ))
    (eigenpack P Q F hF b lam he) (pack P Q X hX) ρ hρ j hHigh
    (fun i hi => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hLow i hi)
    (pack P Q V hV) (by rwa [norm_pack])
  change ‖coord (F (coord.symm (coord X))) - ⟪coord V, coord X⟫_ℂ • coord V‖ ≤
    (ρ + 2 * ‖(b j).val - coord V‖) * ‖coord X‖ at h
  rw [LinearEquiv.symm_apply_apply, inner_coord, ← map_smul, ← map_sub, norm_coord,
    ← coord.apply_symm_apply (b j).val, ← map_sub, norm_coord, norm_coord] at h
  exact h

end Papers.LowTotalDegree.BCSHalting.ALTMatrixRectangleApproximation
