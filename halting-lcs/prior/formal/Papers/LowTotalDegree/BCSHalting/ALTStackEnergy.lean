module

public import Papers.LowTotalDegree.BCSHalting.ALTActualStack
public import Papers.LowTotalDegree.BCSHalting.ALTIntertwiningCoarea
public import Papers.LowTotalDegree.BCSHalting.ALTInverseRoot
import Mathlib.Tactic

/-! Square-root energy of the actual covering sum in ALT Theorem 4.3,
Step 2, with the original dimension and coefficient two. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStackEnergy

open Matrix Round ALTNormalizedCoarea ALTActualStack ALTStackedFamily ALTMatrixCoarea
open ALTIntertwiningCoarea ALTStretchRectBlocks ALTDilationFunctional ALTTracialEnergy
open ALTTheorem34 ALTHermitianCoarea ALTHermitianLipschitz ALTInverseRoot
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {h k j l : Type} [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k]
  [Fintype j] [Fintype l]

local notation "H" => Matrix h h ℂ
local notation "K" => Matrix k k ℂ
local notation "A" => Matrix k h ℂ
local notation "Dmat" => Matrix (h ⊕ k) (h ⊕ k) ℂ

def absReal (x : ℝ) : ℝ := |x|

theorem abs_comm_bound (w : unitary H) (X : H) (hX : X.IsHermitian) :
    ‖(w : H) * cfc absReal X - (cfc absReal X) * (w : H)‖ ≤
      ‖(w : H) * X - X * (w : H)‖ := by
  let B := basis w X
  have hB : B.IsHermitian := by
    change star (basis w X) = basis w X
    rw [← map_star, show star X = X from hX.eq]
  have hφ : Continuous (basis w : H → H) := by
    change Continuous fun Y : H => (w : H) * Y * (w : H)ᴴ
    fun_prop
  have hMap : basis w (cfc absReal X) = cfc absReal B :=
    StarAlgHomClass.map_cfc (S := ℂ) (basis w) absReal X
      (spectrum_continuousOn X hX _) hφ hX.isSelfAdjoint hB.isSelfAdjoint
  rw [comm_norm_eq_conj, comm_norm_eq_conj]
  change ‖basis w (cfc absReal X) - cfc absReal X‖ ≤ ‖B - X‖
  rw [hMap, hB.cfc_eq, hX.cfc_eq]
  change ‖spectralMap hB absReal - spectralMap hX absReal‖ ≤ ‖B - X‖
  simpa only [one_mul] using spectralMap_lipschitz B X hB hX absReal 1 zero_le_one
    (fun i z => by
      simpa only [one_mul, absReal] using
        abs_abs_sub_abs_le_abs_sub (hB.eigenvalues i) (hX.eigenvalues z))

theorem abs_dilation (F : A) :
    cfc absReal (dilation F) =
      Matrix.fromBlocks (CFC.sqrt (Fᴴ * F)) 0 0 (CFC.sqrt (F * Fᴴ)) := by
  let D := dilation F
  have hD : D.IsHermitian := dilation_hermitian F
  have hX := Matrix.posSemidef_conjTranspose_mul_self F
  have hY := Matrix.posSemidef_self_mul_conjTranspose F
  have he (x : ℝ) : |x| = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
  have hComp : cfc absReal (dilation F) = cfc Real.sqrt (dilation F ^ 2) := by
    rw [show absReal = fun x : ℝ => √(x ^ 2) from funext he]
    exact cfc_comp_pow Real.sqrt 2 D
      ((D.finite_real_spectrum.image (fun x : ℝ => x ^ 2)).continuousOn _) hD
  rw [hComp, dilation_sq, cfc_blockDiag _ _ hX.isHermitian hY.isHermitian]
  have hX' : CFC.sqrt (Fᴴ * F) = cfc Real.sqrt (Fᴴ * F) := by
    rw [CFC.sqrt_eq_real_sqrt _ (Matrix.nonneg_iff_posSemidef.mpr hX),
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp)]
  have hY' : CFC.sqrt (F * Fᴴ) = cfc Real.sqrt (F * Fᴴ) := by
    rw [CFC.sqrt_eq_real_sqrt _ (Matrix.nonneg_iff_posSemidef.mpr hY),
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp)]
  rw [hX', hY']

theorem norm_sq_diag (X : H) (Y : K) :
    ‖(Matrix.fromBlocks X 0 0 Y : Dmat)‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  rw [frobenius_sq_entries_rect, frobenius_sq_entries_rect, frobenius_sq_entries_rect]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero,
    Finset.sum_const_zero, zero_add, add_zero]

theorem left_block_energy (U : l → unitary H) (V : l → unitary K) (X : H) (Y : K) :
    energy U X ≤ energy (fun a => diagonalUnitary (U a) (V a)) (Matrix.fromBlocks X 0 0 Y) := by
  unfold energy
  apply Finset.sum_le_sum
  intro a _
  have he : (diagonalUnitary (U a) (V a) : Dmat) * Matrix.fromBlocks X 0 0 Y -
      Matrix.fromBlocks X 0 0 Y * (diagonalUnitary (U a) (V a) : Dmat) =
      Matrix.fromBlocks ((U a : H) * X - X * (U a : H)) 0 0
        ((V a : K) * Y - Y * (V a : K)) := by
    unfold diagonalUnitary
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext (i | i) (z | z) <;> simp [Matrix.sub_apply]
  rw [he, norm_sq_diag]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rect_sqrt_energy (U : l → unitary H) (V : l → unitary K) (F : A) :
    normalizedEnergy U (CFC.sqrt (Fᴴ * F)) ≤ 2 * intertwining U V F := by
  let W (a : l) := diagonalUnitary (U a) (V a)
  have habs : energy W (cfc absReal (dilation F)) ≤ energy W (dilation F) := by
    unfold energy
    exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
      (abs_comm_bound (W a) (dilation F) (dilation_hermitian F)) 2
  have h := left_block_energy U V (CFC.sqrt (Fᴴ * F)) (CFC.sqrt (F * Fᴴ))
  rw [← abs_dilation F] at h
  have he := h.trans habs
  rw [energy_dilation] at he
  unfold normalizedEnergy intertwining denom
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem sum_sqrt_energy [Nonempty h] (U : l → unitary H) (q : j → H)
    (hq : ∀ i, IsProj (q i)) (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3) :
    normalizedEnergy U (CFC.sqrt (∑ i, q i)) ≤ 2 * ∑ i, normalizedEnergy U (q i) := by
  classical
  obtain ⟨Y⟩ := exists_actual_stack U q hq hTrace
  have hF : ((columnStack Y.frames)ᴴ)ᴴ * (columnStack Y.frames)ᴴ = ∑ i, q i := by
    rw [Matrix.conjTranspose_conjTranspose, columnStack_gram]
    exact Finset.sum_congr rfl fun i _ => (Y.frame i).2
  have h := rect_sqrt_energy U Y.units (columnStack Y.frames)ᴴ
  rw [hF] at h
  exact h.trans (mul_le_mul_of_nonneg_left Y.row_error (by norm_num))

end Papers.LowTotalDegree.BCSHalting.ALTStackEnergy
