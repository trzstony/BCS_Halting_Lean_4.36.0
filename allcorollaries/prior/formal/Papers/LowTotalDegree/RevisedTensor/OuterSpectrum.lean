module

public import Papers.LowTotalDegree.RevisedTensor.OuterFraction
import Mathlib.Tactic

/-! The three-index scalar denominator in the outer matrix fraction (M13). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

variable {H I O : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- Apply one spectral basis to all three input positions. -/
noncomputable def threeIndexBasis (U : Matrix I I ℂ) :
    Matrix ((H × (I × I)) × (I × O)) ((H × (I × I)) × (I × O)) ℂ :=
  ((1 : Matrix H H ℂ) ⊗ₖ (U ⊗ₖ U)) ⊗ₖ (U ⊗ₖ (1 : Matrix O O ℂ))

/-- The coefficient before taking its inverse. -/
noncomputable def outerCoeff (D : Matrix I I ℂ) :
    Matrix ((H × (I × I)) × (I × O)) ((H × (I × I)) × (I × O)) ℂ :=
  1 + (historySlotOne D + historySlotTwo D) ⊗ₖ (D⁻¹ ⊗ₖ (1 : Matrix O O ℂ))

omit [Fintype H] [Fintype O] in
theorem outerCoeff_diagonal (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    outerCoeff (H := H) (O := O) (diagonal fun i => (d i : ℂ)) =
      diagonal fun z => ((1 + (d z.1.2.1 + d z.1.2.2) / d z.2.1 : ℝ) : ℂ) := by
  have hinv : (diagonal fun i => (d i : ℂ))⁻¹ = diagonal fun i => ((d i)⁻¹ : ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')
  rw [outerCoeff, hinv]
  simp only [historySlotOne, historySlotTwo, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, mul_one, one_mul, Matrix.diagonal_add,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]

theorem threeIndexBasis_right (U : Matrix I I ℂ) (hr : U * Uᴴ = 1) :
    threeIndexBasis (H := H) (O := O) U * (threeIndexBasis U)ᴴ = 1 := by
  simp only [threeIndexBasis, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hr, Matrix.mul_one, Matrix.one_kronecker_one]

theorem outerCoeff_spectral {D U : Matrix I I ℂ} (hD : D.PosDef)
    (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (d : I → ℝ) (hspec : Uᴴ * D * U = diagonal fun i => (d i : ℂ)) :
    (threeIndexBasis (H := H) (O := O) U)ᴴ * outerCoeff D * threeIndexBasis U =
      outerCoeff (diagonal fun i => (d i : ℂ)) := by
  have hdi := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hi : Uᴴ * D⁻¹ * U = (diagonal fun i => (d i : ℂ))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hspec]
    calc
      _ = Uᴴ * D * (U * Uᴴ) * D⁻¹ * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hr, mul_one, Matrix.mul_assoc Uᴴ D, Matrix.mul_nonsing_inv _ hdi, mul_one, hl]
  simp only [outerCoeff, threeIndexBasis, historySlotOne, historySlotTwo,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.add_kronecker, ← Matrix.mul_kronecker_mul,
    hl, hspec, hi, Matrix.one_kronecker_one]

omit [Fintype H] [Fintype O] in
theorem outerCoeff_pd {D : Matrix I I ℂ} (hD : D.PosDef) :
    (outerCoeff (H := H) (O := O) D).PosDef :=
  PosDef.one.add_posSemidef
    (((PosSemidef.one.kronecker (hD.posSemidef.kronecker PosSemidef.one)).add
      (PosSemidef.one.kronecker (PosSemidef.one.kronecker hD.posSemidef))).kronecker
        (hD.inv.posSemidef.kronecker PosSemidef.one))

/-- The upper score is the sum of the exact three-position fractions. -/
theorem outerFraction_spectral {D U : Matrix I I ℂ} (hD : D.PosDef)
    (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (hspec : Uᴴ * D * U = diagonal fun i => (d i : ℂ))
    (t : (H × (I × I)) × (I × O) → ℂ) :
    inverseForm (outerCoeff D) t =
      ∑ z, d z.2.1 / (d z.1.2.1 + d z.1.2.2 + d z.2.1) *
        Complex.normSq (((threeIndexBasis U)ᴴ *ᵥ t) z) := by
  let C := threeIndexBasis (H := H) (O := O) U
  let e : (H × (I × I)) × (I × O) → ℝ :=
    fun z => 1 + (d z.1.2.1 + d z.1.2.2) / d z.2.1
  have he (z) : 0 < e z := by
    dsimp [e]
    exact add_pos zero_lt_one (div_pos (add_pos (hd _) (hd _)) (hd _))
  have hc : Cᴴ * outerCoeff D * C = diagonal fun z => (e z : ℂ) :=
    (outerCoeff_spectral hD hl hr d hspec).trans (outerCoeff_diagonal d hd)
  have hp : (diagonal fun z => (e z : ℂ)).PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun z => ?_
    rw [Complex.pos_iff]
    simp [he z]
  have hs : Function.Surjective (fun v => C *ᵥ v) := by
    intro v
    refine ⟨Cᴴ *ᵥ v, ?_⟩
    change C *ᵥ (Cᴴ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, threeIndexBasis_right U hr, Matrix.one_mulVec]
  have hh := payoff_sup_congr_eq C (outerCoeff D) t hs
  rw [hc, payoff_sup_eq_inverse hp, payoff_sup_eq_inverse (outerCoeff_pd hD)] at hh
  change inverseForm (diagonal fun z => (e z : ℂ)) (Cᴴ *ᵥ t) = inverseForm (outerCoeff D) t at hh
  rw [← hh, inverseForm_diagonal e (fun z => (he z).ne')]
  refine sum_congr rfl fun z _ => ?_
  dsimp [e, C]
  have hden : 1 + (d z.1.2.1 + d z.1.2.2) / d z.2.1 =
      (d z.1.2.1 + d z.1.2.2 + d z.2.1) / d z.2.1 := by
    rw [add_div (d z.1.2.1 + d z.1.2.2) (d z.2.1), div_self (hd z.2.1).ne', add_comm]
  rw [hden, div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm]

end Papers.LowTotalDegree.RevisedTensor
