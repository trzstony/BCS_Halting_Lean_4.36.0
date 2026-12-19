module

public import Papers.LowTotalDegree.RevisedTensor.CheckedCoefficient
import Mathlib.Tactic

/-! Rectangular pullback of the weighted score: the (M13) square on the full output space. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {I J O : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O]

/-- The ambient matrix fraction upper bound. No injectivity or surjectivity of the
checked-coordinate matrix is needed. -/
theorem weightedScore_outer_change (μ : I × (I × O) → ℂ)
    (U : Matrix I J ℂ) {E : Matrix J J ℂ} (hE : E.PosSemidef)
    {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef) :
    let G := CFC.sqrt P
    let D := G⁻¹ * T * G⁻¹
    let t := (Uᴴ ⊗ₖ (G ⊗ₖ (1 : Matrix O O ℂ))) *ᵥ μ
    weightedScore μ (U * Uᴴ) (U * E * Uᴴ) P T ≤
      inverseForm (1 + E ⊗ₖ (D⁻¹ ⊗ₖ (1 : Matrix O O ℂ))) t := by
  let G := CFC.sqrt P
  let D := G⁻¹ * T * G⁻¹
  let C := Uᴴ ⊗ₖ (G⁻¹ ⊗ₖ (1 : Matrix O O ℂ))
  let t := (Uᴴ ⊗ₖ (G ⊗ₖ (1 : Matrix O O ℂ))) *ᵥ μ
  let H := 1 + E ⊗ₖ (D⁻¹ ⊗ₖ (1 : Matrix O O ℂ))
  have hG : G * G = P := by simpa only [G, pow_two] using CFC.sq_sqrt P
  have hGh : G.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hGdet : IsUnit G.det := sqrt_det_unit_of_posDef hP
  have hl := Matrix.nonsing_inv_mul G hGdet
  have hr := Matrix.mul_nonsing_inv G hGdet
  have hD : D.PosDef := normalized_test_pd hP hT
  have hH : H.PosDef :=
    PosDef.one.add_posSemidef (hE.kronecker (hD.inv.posSemidef.kronecker PosSemidef.one))
  have hD₁ : G * D * G = T := by
    simp only [D, Matrix.mul_assoc, hl, Matrix.mul_one]
    rw [← Matrix.mul_assoc G G⁻¹, hr, Matrix.one_mul]
  have hD₂ : G⁻¹ * D⁻¹ * G⁻¹ = T⁻¹ := by
    have he := congrArg Inv.inv hD₁
    simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc] using he
  have hPinv : G⁻¹ * G⁻¹ = P⁻¹ := by rw [← hG, Matrix.mul_inv_rev]
  have hcoeff : Cᴴ * H * C = scoreCoeff (O := O) (U * Uᴴ) (U * E * Uᴴ) P T := by
    simp only [H, C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, jointIndex, scoreCoeff,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, hGh.inv.eq, ← Matrix.mul_kronecker_mul, hPinv, hD₂]
  have hv : Cᴴ *ᵥ t = firstIndex (U * Uᴴ) *ᵥ μ := by
    dsimp only [C, t]
    rw [Matrix.mulVec_mulVec]
    simp only [firstIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one, hGh.inv.eq, ← Matrix.mul_kronecker_mul, hl, Matrix.one_mul,
      Matrix.one_kronecker_one]
  change weightedScore μ (U * Uᴴ) (U * E * Uᴴ) P T ≤ inverseForm H t
  rw [weightedScore, ← hcoeff, ← hv, inverseForm, ← payoff_sup_eq_inverse hH]
  exact payoff_sup_congr_le C hH t

set_option maxHeartbeats 600000 in
-- Compose the actual iterated-list Grams with the rectangular change in (M13).
open scoped Classical in
/-- The outer upper bound for the very same two checked lists used in (M12). -/
theorem checked_outer_fraction {Q A N : Type*} [Fintype Q] [Fintype A] [Fintype N]
    (e : I → Matrix N N ℂ) (μ : I × (I × O) → ℂ)
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) {R : Matrix N N ℂ} (hR : R.IsHermitian)
    {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (hpR : P ∈ realCovariance I) (htR : T ∈ realCovariance I) (n : ℕ) :
    let G := CFC.sqrt P
    let D := G⁻¹ * T * G⁻¹
    let U := listCoordinate e (fun z : CheckPath Q A Unit n × (I × I) =>
      checkAlong p L n z.1 (W z.2.1 * R * W z.2.2))
    let Y := listGram e (checkedListPower p L (fun z : I × I => W z.1 * R * W z.2) n)
    let S := listGram e (mixedTestFamily (checkedListPower p L
      (fun z : I × I => rotateList (CFC.sqrt D) W z.1 * R * W z.2) n))
    let t := (Uᴴ ⊗ₖ (G ⊗ₖ (1 : Matrix O O ℂ))) *ᵥ μ
    weightedScore μ Y S P T ≤
      inverseForm (1 + (historySlotOne D + historySlotTwo D) ⊗ₖ
        (D⁻¹ ⊗ₖ (1 : Matrix O O ℂ))) t := by
  classical
  let D := (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹
  let F := CFC.sqrt D
  let H := CheckPath Q A Unit n
  have hD := normalized_test_pd hP hT
  obtain ⟨E, hE⟩ := normalized_test_real hpR.1 htR.1 hpR.2 htR.2
  have hreal (i j : I) : (D i j).im = 0 := by
    change (((CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹) i j).im = 0
    rw [hE]
    simp
  have hF := sqrt_is_real hD.posSemidef hreal
  have hFF : F * Fᴴ = D := by
    rw [show Fᴴ = F from (CFC.sqrt_nonneg D).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hs := checked_mixedTest_gram e p L W hW hR F hF n
  dsimp only at hs
  rw [hFF] at hs
  have hY := checked_pair_gram_history e p L W R n
  dsimp only at hY
  have hS : (historySlotOne (H := H) D + historySlotTwo D).PosSemidef := by
    exact (PosSemidef.one.kronecker (hD.posSemidef.kronecker PosSemidef.one)).add
      (PosSemidef.one.kronecker (PosSemidef.one.kronecker hD.posSemidef))
  dsimp only
  rw [hY, hs]
  exact weightedScore_outer_change μ _ hS hP hT

end Papers.LowTotalDegree.RevisedTensor
