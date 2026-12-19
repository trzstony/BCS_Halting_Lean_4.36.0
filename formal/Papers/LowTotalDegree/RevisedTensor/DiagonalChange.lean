module

public import Papers.LowTotalDegree.RevisedTensor.WeightedScore
public import Papers.LowTotalDegree.RevisedTensor.DiagonalFractions
import Mathlib.Tactic

/-! The noncommuting change of variables for the diagonal minimax score (M9). -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- With the actual normalized test (D=P^{-1/2}TP^{-1/2}), change the optimizing
tensor bijectively. The two square roots never need to commute with the test. -/
theorem weightedScore_self_change
    (μ : I × (I × O) → ℂ) {P T : Matrix I I ℂ} (hP : P.PosDef) :
    let G := CFC.sqrt P
    let D := G⁻¹ * T * G⁻¹
    weightedScore μ P T P T =
      ⨆ z, quadraticPayoff (1 + jointIndex D D⁻¹) (jointIndex G G *ᵥ μ) z := by
  let G := CFC.sqrt P
  let D := G⁻¹ * T * G⁻¹
  let C := jointIndex (O := O) G G⁻¹
  let H := 1 + jointIndex (O := O) D D⁻¹
  have hG : G * G = P := by
    simpa only [G, pow_two] using CFC.sq_sqrt P
  have hGh : G.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hGdet : IsUnit G.det := by
    have hp := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    rw [← hG, Matrix.det_mul] at hp
    exact isUnit_of_mul_isUnit_left hp
  have hl := Matrix.nonsing_inv_mul G hGdet
  have hr := Matrix.mul_nonsing_inv G hGdet
  have hC : Cᴴ = C := by
    simp only [C, jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hGh.eq, hGh.inv.eq]
  have hD₁ : G * D * G = T := by
    simp only [D, Matrix.mul_assoc, hl, Matrix.mul_one]
    rw [← Matrix.mul_assoc G G⁻¹, hr, Matrix.one_mul]
  have hD₂ : G⁻¹ * D⁻¹ * G⁻¹ = T⁻¹ := by
    have he := congrArg Inv.inv hD₁
    simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc] using he
  have hPinv : G⁻¹ * G⁻¹ = P⁻¹ := by rw [← hG, Matrix.mul_inv_rev]
  have hcoeff : Cᴴ * H * C = scoreCoeff (O := O) P T P T := by
    rw [hC]
    simp only [H, C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, jointIndex, scoreCoeff,
      ← Matrix.mul_kronecker_mul, hG, hPinv, hD₁, hD₂]
  have hv : Cᴴ *ᵥ (jointIndex G G *ᵥ μ) = firstIndex P *ᵥ μ := by
    rw [hC, Matrix.mulVec_mulVec]
    simp only [C, jointIndex, firstIndex, ← Matrix.mul_kronecker_mul, hG, hl, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hright : C * jointIndex G⁻¹ G = 1 := by
    simp only [C, jointIndex, ← Matrix.mul_kronecker_mul, hl, hr, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hsurj : Function.Surjective (fun z : I × (I × O) → ℂ => C *ᵥ z) := by
    intro v
    exact ⟨jointIndex G⁻¹ G *ᵥ v, by
      change C *ᵥ (jointIndex G⁻¹ G *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩
  change weightedScore μ P T P T = ⨆ z, quadraticPayoff H (jointIndex G G *ᵥ μ) z
  rw [← payoff_sup_congr_eq C H (jointIndex G G *ᵥ μ) hsurj, hcoeff, hv, weightedScore]

omit [Fintype O] in
/-- Diagonal evaluation of the normalized two-position coefficient. -/
theorem normalized_diagonal_coeff (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    (1 : Matrix (I × (I × O)) (I × (I × O)) ℂ) +
      jointIndex (Matrix.diagonal fun i => (d i : ℂ))
        (Matrix.diagonal fun i => (d i : ℂ))⁻¹ =
        Matrix.diagonal fun i : I × (I × O) => ((1 + d i.1 / d i.2.1 : ℝ) : ℂ) := by
  have hinv : (Matrix.diagonal fun i => (d i : ℂ))⁻¹ =
      Matrix.diagonal fun i => ((d i)⁻¹ : ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => (d i : ℂ) * (d i : ℂ)⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')
    rw [h, Matrix.diagonal_one]
  have hc : (1 : Matrix (I × (I × O)) (I × (I × O)) ℂ) +
      jointIndex (Matrix.diagonal fun i => (d i : ℂ))
        (Matrix.diagonal fun i => ((d i)⁻¹ : ℂ)) =
        Matrix.diagonal fun i : I × (I × O) => ((1 + d i.1 / d i.2.1 : ℝ) : ℂ) := by
    simp only [jointIndex, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
      mul_one, Matrix.diagonal_add, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  rw [hinv, hc]

/-- The exact half-mass score in coordinates with diagonal normalized test and
reflected squared amplitudes. The normalized change does not impose P T = T P. -/
theorem weightedScore_self_diagonal
    (μ : I × (I × O) → ℂ) {P T : Matrix I I ℂ} (hP : P.PosDef)
    (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (hD : (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹ = Matrix.diagonal fun i => (d i : ℂ))
    (href : let t := jointIndex (CFC.sqrt P) (CFC.sqrt P) *ᵥ μ
      ∀ i j, (∑ k, Complex.normSq (t (i, j, k))) = ∑ k, Complex.normSq (t (j, i, k))) :
    weightedScore μ P T P T =
      (∑ i, Complex.normSq ((jointIndex (CFC.sqrt P) (CFC.sqrt P) *ᵥ μ) i)) / 2 := by
  rw [weightedScore_self_change μ hP]
  rw [hD]
  rw [normalized_diagonal_coeff d hd]
  exact diagonal_pair_payoff d hd _ href

end Papers.LowTotalDegree.RevisedTensor
