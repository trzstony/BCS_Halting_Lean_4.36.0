module

public import Papers.LowTotalDegree.BCSHalting.ALTMatrixRectangleApproximation
import Mathlib.Tactic

/-! Normalizing a physical matrix gives the exact trace-quotient line projector. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTMatrixNormalLine

open Matrix ALTMatrixHilbert
open scoped Matrix.Norms.Frobenius ComplexOrder

variable {d : Type} [Fintype d]
local notation "M" => Matrix d d ℂ

def normed (W : M) : M := ((‖W‖ : ℂ)⁻¹) • W

theorem trace_gram (W : M) : (Wᴴ * W).trace = ((‖W‖ : ℂ) ^ 2) := by
  classical
  have h := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self W).trace_nonneg
  rw [← Complex.ofReal_pow, ALTProjectionThreshold.frobenius_sq_trace]
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · simpa only [Complex.ofReal_im] using h.2.symm

theorem normed_coord (W : M) :
    coord (normed W) = ALTSpectralLineApproximation.normalize (coord W) := by
  rw [normed, map_smul, ALTSpectralLineApproximation.normalize, norm_coord]

theorem normed_unit (W : M) (hW : W ≠ 0) : ‖normed W‖ = 1 := by
  rw [← norm_coord, normed_coord]
  apply ALTSpectralLineApproximation.normalize_unit
  exact fun h => hW (coord.injective (h.trans coord.map_zero.symm))

theorem normed_supported (P Q W : M) (hW : W ∈ supported P Q) :
    normed W ∈ supported P Q := (supported P Q).smul_mem _ hW

theorem normed_distance (W Z : M) (hW : W ≠ 0) (hZ : Z ≠ 0) :
    ‖normed W - normed Z‖ ≤ 2 * ‖W - Z‖ / ‖W‖ := by
  have hw : coord W ≠ 0 := fun h => hW (coord.injective (h.trans coord.map_zero.symm))
  have hz : coord Z ≠ 0 := fun h => hZ (coord.injective (h.trans coord.map_zero.symm))
  have h := ALTSpectralLineApproximation.normalize_difference (coord W) (coord Z) hw hz
  simpa only [← normed_coord, ← map_sub, norm_coord] using h

theorem normed_line (W X : M) :
    ((normed W)ᴴ * X).trace • normed W = ((Wᴴ * X).trace / (Wᴴ * W).trace) • W := by
  have hc : star (((‖W‖ : ℝ) : ℂ)⁻¹) = ((‖W‖ : ℂ)⁻¹) := by simp
  simp only [normed, Matrix.conjTranspose_smul, hc, Matrix.smul_mul, Matrix.trace_smul,
    smul_smul, smul_eq_mul, trace_gram]
  congr 1
  rw [div_eq_mul_inv, pow_two, _root_.mul_inv_rev]
  ring

theorem normed_smul_pos (a : ℝ) (ha : 0 < a) (U : M) (hu : ‖U‖ = 1) :
    normed ((a : ℂ) • U) = U := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [normed, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hu,
    mul_one, smul_smul, inv_mul_cancel₀ ha', one_smul]

theorem bound_polar_line (P Q : M) (F : M →ₗ[ℂ] M)
    (hF : ∀ X ∈ supported P Q, F X ∈ supported P Q)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (rectangle P Q)) (lam : ι → ℝ)
    (he : ∀ i, F (coord.symm (b i).val) = (lam i : ℂ) • coord.symm (b i).val)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (j : ι) (hHigh : ‖(lam j : ℂ) - 1‖ ≤ ρ)
    (hLow : ∀ i, i ≠ j → |lam i| ≤ ρ)
    (a η : ℝ) (ha : 0 < a) (W X : M) (hW : W ∈ supported P Q) (hw : W ≠ 0)
    (hClose : ‖(a : ℂ) • coord.symm (b j).val - W‖ ≤ η * a)
    (hX : X ∈ supported P Q) :
    ‖F X - ((Wᴴ * X).trace / (Wᴴ * W).trace) • W‖ ≤ (ρ + 4 * η) * ‖X‖ := by
  let U := coord.symm (b j).val
  have hU : ‖U‖ = 1 := by
    rw [← norm_coord, LinearEquiv.apply_symm_apply]
    exact b.norm_eq_one j
  have hUa : ‖(a : ℂ) • U‖ = a := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hU, mul_one]
  have hUne : (a : ℂ) • U ≠ 0 := by rw [← norm_ne_zero_iff, hUa]; exact ha.ne'
  have hd := normed_distance ((a : ℂ) • U) W hUne hw
  rw [normed_smul_pos a ha U hU, hUa] at hd
  have hNear : ‖U - normed W‖ ≤ 2 * η :=
    hd.trans ((div_le_iff₀ ha).mpr (by linarith only [hClose]))
  rw [← normed_line W X]
  apply (ALTMatrixRectangleApproximation.bound_high P Q F hF b lam he ρ hρ j hHigh hLow
    (normed W) X (normed_supported P Q W hW) (normed_unit W hw) hX).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg X)
  change ρ + 2 * ‖U - normed W‖ ≤ ρ + 4 * η
  linarith only [hNear]


end Papers.LowTotalDegree.BCSHalting.ALTMatrixNormalLine
