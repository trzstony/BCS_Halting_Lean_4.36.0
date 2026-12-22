module

public import Papers.LowTotalDegree.RevisedTensor.MatrixFraction
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The actual two-penalty variational score of (M7), with two auxiliary indices and
a free matrix-output index. The same formula is defined on singular challengers. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- The action of a covariance on the first index. -/
noncomputable def firstIndex (Y : Matrix I I ℂ) : Matrix (I × (I × O)) (I × (I × O)) ℂ :=
  Y ⊗ₖ (1 : Matrix (I × O) (I × O) ℂ)

/-- The action of a covariance on the second index. -/
noncomputable def secondIndex (P : Matrix I I ℂ) : Matrix (I × (I × O)) (I × (I × O)) ℂ :=
  (1 : Matrix I I ℂ) ⊗ₖ (P ⊗ₖ (1 : Matrix O O ℂ))

/-- Joint action on distinct indices, leaving the last index untouched. -/
noncomputable def jointIndex (Y P : Matrix I I ℂ) : Matrix (I × (I × O)) (I × (I × O)) ℂ :=
  Y ⊗ₖ (P ⊗ₖ (1 : Matrix O O ℂ))

theorem jointIndex_eq (Y P : Matrix I I ℂ) :
    jointIndex (O := O) Y P = firstIndex Y * secondIndex P := by
  simp only [jointIndex, firstIndex, secondIndex, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- Pull one inverse penalty into the inverse-form function, with the fixed challenger
square root acting on the linear vector. This is the noncommutative step behind joint
convexity in the competing vector and covariance. -/
theorem jointIndex_penalty_factor (F P : Matrix I I ℂ) (z : I × (I × O) → ℂ) :
    realForm (jointIndex (Fᴴ * F) P⁻¹) z z =
      inverseForm (secondIndex P) (firstIndex F *ᵥ z) := by
  have hinv : (secondIndex (O := O) P)⁻¹ = secondIndex P⁻¹ := by
    simp [secondIndex, Matrix.inv_kronecker]
  have hfact : (firstIndex (O := O) F)ᴴ * secondIndex P⁻¹ * firstIndex F =
      jointIndex (Fᴴ * F) P⁻¹ := by
    simp only [firstIndex, secondIndex, jointIndex, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hherm (A : Matrix (I × (I × O)) (I × (I × O)) ℂ) (u v : I × (I × O) → ℂ) :
      (star (A *ᵥ u) ⬝ᵥ v).re = (star u ⬝ᵥ (Aᴴ *ᵥ v)).re := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  have hs (u v : I × (I × O) → ℂ) :
      (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
    rw [star_dotProduct, Complex.star_def, Complex.conj_re]
  rw [inverseForm, hinv, hs (secondIndex P⁻¹ *ᵥ (firstIndex F *ᵥ z)), hherm]
  simp only [realForm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hfact]

omit [Fintype I] [Fintype O] in
lemma secondIndex_mix (P Q : Matrix I I ℂ) (a b : ℝ) :
    secondIndex (O := O) ((a : ℂ) • P + (b : ℂ) • Q) =
      (a : ℂ) • secondIndex P + (b : ℂ) • secondIndex Q := by
  simp only [secondIndex, add_kronecker, smul_kronecker, kronecker_add, kronecker_smul]

/-- Joint convexity of one penalty in the tensor and its maximizing covariance. -/
theorem penalty_mix_le (F : Matrix I I ℂ) {P Q : Matrix I I ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (v w : I × (I × O) → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : ((a : ℂ) • P + (b : ℂ) • Q).PosDef) :
    realForm (jointIndex (Fᴴ * F) (((a : ℂ) • P + (b : ℂ) • Q)⁻¹))
        ((a : ℂ) • v + (b : ℂ) • w) ((a : ℂ) • v + (b : ℂ) • w) ≤
      a * realForm (jointIndex (Fᴴ * F) P⁻¹) v v +
      b * realForm (jointIndex (Fᴴ * F) Q⁻¹) w w := by
  have hs {A : Matrix I I ℂ} (hA : A.PosDef) : (secondIndex (O := O) A).PosDef :=
    PosDef.one.kronecker (hA.kronecker PosDef.one)
  have hM' := hs hM
  rw [secondIndex_mix] at hM'
  simp only [jointIndex_penalty_factor, secondIndex_mix, Matrix.mulVec_add, Matrix.mulVec_smul]
  exact inverseForm_mix_le (hs hP) (hs hQ) _ _ ha hb hM'

/-- The two quadratic penalties of (M7) sum to one positive coefficient. -/
noncomputable def scoreCoeff (Y S P T : Matrix I I ℂ) :
    Matrix (I × (I × O)) (I × (I × O)) ℂ :=
  jointIndex Y P⁻¹ + jointIndex S T⁻¹

/-- The weighted variational payoff, as a genuine finite matrix supremum. -/
noncomputable def weightedScore (μ : I × (I × O) → ℂ) (Y S P T : Matrix I I ℂ) : ℝ :=
  ⨆ z : I × (I × O) → ℂ, quadraticPayoff (scoreCoeff Y S P T) (firstIndex Y *ᵥ μ) z

omit [Fintype O] in
theorem scoreCoeff_psd {Y S P T : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hP : P.PosDef) (hT : T.PosDef) :
    (scoreCoeff (O := O) Y S P T).PosSemidef :=
  (hY.kronecker (hP.inv.posSemidef.kronecker PosSemidef.one)).add
    (hS.kronecker (hT.inv.posSemidef.kronecker PosSemidef.one))

omit [Fintype O] in
theorem scoreCoeff_pd {Y S P T : Matrix I I ℂ}
    (hY : Y.PosDef) (hS : S.PosDef) (hP : P.PosDef) (hT : T.PosDef) :
    (scoreCoeff (O := O) Y S P T).PosDef :=
  (hY.kronecker (hP.inv.kronecker PosDef.one)).add_posSemidef
    (hS.posSemidef.kronecker (hT.inv.posSemidef.kronecker PosSemidef.one))

theorem first_penalty_solution (μ : I × (I × O) → ℂ)
    {Y P : Matrix I I ℂ} (hP : P.PosDef) :
    jointIndex Y P⁻¹ *ᵥ (secondIndex P *ᵥ μ) = firstIndex Y *ᵥ μ := by
  have hMul : jointIndex (O := O) Y P⁻¹ * secondIndex P = firstIndex Y := by
    simp only [jointIndex, secondIndex, firstIndex, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), one_kronecker_one]
  rw [Matrix.mulVec_mulVec, hMul]

lemma scoreCoeff_form (Y S P T : Matrix I I ℂ) (z : I × (I × O) → ℂ) :
    realForm (scoreCoeff Y S P T) z z =
      realForm (jointIndex Y P⁻¹) z z + realForm (jointIndex S T⁻¹) z z := by
  simp only [scoreCoeff, realForm, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

/-- The objective is jointly concave in the candidate tensor and both covariances. No matrix
commutation is needed other than the distinct-index actions in the inverse penalties. -/
theorem payoff_mix_maximizer (μ : I × (I × O) → ℂ) (F G : Matrix I I ℂ)
    {P T P' T' : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (hP' : P'.PosDef) (hT' : T'.PosDef) (v w : I × (I × O) → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMP : ((a : ℂ) • P + (b : ℂ) • P').PosDef)
    (hMT : ((a : ℂ) • T + (b : ℂ) • T').PosDef) :
    a * quadraticPayoff (scoreCoeff (Fᴴ * F) (Gᴴ * G) P T) (firstIndex (Fᴴ * F) *ᵥ μ) v +
      b * quadraticPayoff (scoreCoeff (Fᴴ * F) (Gᴴ * G) P' T') (firstIndex (Fᴴ * F) *ᵥ μ) w ≤
      quadraticPayoff (scoreCoeff (Fᴴ * F) (Gᴴ * G)
        ((a : ℂ) • P + (b : ℂ) • P') ((a : ℂ) • T + (b : ℂ) • T'))
        (firstIndex (Fᴴ * F) *ᵥ μ) ((a : ℂ) • v + (b : ℂ) • w) := by
  have hp := penalty_mix_le F hP hP' v w ha hb hMP
  have ht := penalty_mix_le G hT hT' v w ha hb hMT
  simp only [quadraticPayoff, scoreCoeff_form, star_add, sub_eq_add_neg, add_dotProduct,
    star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    Complex.add_re]
  linarith

/-- Uniform pointwise upper bound for the variational objective, including singular
challengers. This is (M8) before rewriting the upper bound as a marginal trace. -/
theorem weightedPayoff_le (μ : I × (I × O) → ℂ) {Y S P T : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hP : P.PosDef) (hT : T.PosDef)
    (z : I × (I × O) → ℂ) :
    quadraticPayoff (scoreCoeff Y S P T) (firstIndex Y *ᵥ μ) z ≤
      realForm (jointIndex Y P⁻¹) (secondIndex P *ᵥ μ) (secondIndex P *ᵥ μ) := by
  have hA : (jointIndex (O := O) Y P⁻¹).PosSemidef :=
    hY.kronecker (hP.inv.posSemidef.kronecker PosSemidef.one)
  have hB : (jointIndex (O := O) S T⁻¹).PosSemidef :=
    hS.kronecker (hT.inv.posSemidef.kronecker PosSemidef.one)
  have hn : 0 ≤ realForm (jointIndex S T⁻¹) z z := by
    simpa only [realForm, RCLike.re_to_complex] using hB.re_dotProduct_nonneg z
  refine le_trans ?_ (payoff_le_at_solution hA (first_penalty_solution μ hP) z)
  have hsplit : realForm (scoreCoeff Y S P T) z z =
      realForm (jointIndex Y P⁻¹) z z + realForm (jointIndex S T⁻¹) z z := by
    simp only [scoreCoeff, realForm, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  simp only [quadraticPayoff, hsplit]
  linarith

theorem weightedScore_bounds (μ : I × (I × O) → ℂ) {Y S P T : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hP : P.PosDef) (hT : T.PosDef) :
    0 ≤ weightedScore μ Y S P T ∧ weightedScore μ Y S P T ≤
      realForm (jointIndex Y P⁻¹) (secondIndex P *ᵥ μ) (secondIndex P *ᵥ μ) := by
  have hle := weightedPayoff_le μ hY hS hP hT
  constructor
  · have hzero : quadraticPayoff (scoreCoeff Y S P T) (firstIndex Y *ᵥ μ) 0 = 0 := by
      simp [quadraticPayoff, realForm]
    rw [← hzero]
    exact le_ciSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hle z⟩ 0
  · exact ciSup_le hle

/-- Convexity in the whole challenger, allowing either component to be singular. -/
theorem weightedScore_mix_challenger (μ : I × (I × O) → ℂ)
    {Y S Y' S' P T : Matrix I I ℂ}
    (hY : Y.PosSemidef) (hS : S.PosSemidef) (hY' : Y'.PosSemidef) (hS' : S'.PosSemidef)
    (hP : P.PosDef) (hT : T.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weightedScore μ ((a : ℂ) • Y + (b : ℂ) • Y') ((a : ℂ) • S + (b : ℂ) • S') P T ≤
      a * weightedScore μ Y S P T + b * weightedScore μ Y' S' P T := by
  unfold weightedScore
  refine ciSup_le fun z => ?_
  have h₁ : scoreCoeff (O := O) ((a : ℂ) • Y + (b : ℂ) • Y')
      ((a : ℂ) • S + (b : ℂ) • S') P T =
      (a : ℂ) • scoreCoeff Y S P T + (b : ℂ) • scoreCoeff Y' S' P T := by
    simp only [scoreCoeff, jointIndex, add_kronecker, smul_kronecker, smul_add]
    abel
  have h₂ : firstIndex ((a : ℂ) • Y + (b : ℂ) • Y') *ᵥ μ =
      (a : ℂ) • (firstIndex Y *ᵥ μ) + (b : ℂ) • (firstIndex Y' *ᵥ μ) := by
    simp only [firstIndex, add_kronecker, smul_kronecker, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [h₁, h₂, payoff_mix]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_ciSup ?_ z) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup ?_ z) hb)
  · exact ⟨_, by rintro _ ⟨w, rfl⟩; exact weightedPayoff_le μ hY hS hP hT w⟩
  · exact ⟨_, by rintro _ ⟨w, rfl⟩; exact weightedPayoff_le μ hY' hS' hP hT w⟩

/-- Evaluation of (M7) in the positive definite interior, used for joint continuity. -/
theorem weightedScore_eq_inverse (μ : I × (I × O) → ℂ) {Y S P T : Matrix I I ℂ}
    (hY : Y.PosDef) (hS : S.PosDef) (hP : P.PosDef) (hT : T.PosDef) :
    weightedScore μ Y S P T = inverseForm (scoreCoeff Y S P T) (firstIndex Y *ᵥ μ) :=
  payoff_sup_eq_inverse (scoreCoeff_pd hY hS hP hT) _

/-- The equality case in (M7) on the interior gives a concrete maximizing tensor. -/
theorem weightedScore_attained (μ : I × (I × O) → ℂ) {Y S P T : Matrix I I ℂ}
    (hY : Y.PosDef) (hS : S.PosDef) (hP : P.PosDef) (hT : T.PosDef) :
    ∃ z, quadraticPayoff (scoreCoeff Y S P T) (firstIndex Y *ᵥ μ) z =
      weightedScore μ Y S P T := by
  let H := scoreCoeff (O := O) Y S P T
  let v := firstIndex (O := O) Y *ᵥ μ
  let x := H⁻¹ *ᵥ v
  have hH := scoreCoeff_pd (O := O) hY hS hP hT
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hv : H *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  refine ⟨x, ?_⟩
  rw [weightedScore_eq_inverse μ hY hS hP hT]
  change quadraticPayoff H v x = inverseForm H v
  change quadraticPayoff H v x = (star x ⬝ᵥ v).re
  rw [← hv, complete_square hH.isHermitian, sub_self]
  simp [realForm, H]

/-- Concavity of the optimized objective in the maximizing pair, for a fixed positive
definite challenger in the regularized domain. -/
theorem weightedScore_mix_maximizer (μ : I × (I × O) → ℂ) {Y S P T P' T' : Matrix I I ℂ}
    (hY : Y.PosDef) (hS : S.PosDef) (hP : P.PosDef) (hT : T.PosDef)
    (hP' : P'.PosDef) (hT' : T'.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMP : ((a : ℂ) • P + (b : ℂ) • P').PosDef)
    (hMT : ((a : ℂ) • T + (b : ℂ) • T').PosDef) :
    a * weightedScore μ Y S P T + b * weightedScore μ Y S P' T' ≤
      weightedScore μ Y S ((a : ℂ) • P + (b : ℂ) • P') ((a : ℂ) • T + (b : ℂ) • T') := by
  obtain ⟨v, hv⟩ := weightedScore_attained μ hY hS hP hT
  obtain ⟨w, hw⟩ := weightedScore_attained μ hY hS hP' hT'
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.posSemidef.nonneg
  obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.posSemidef.nonneg
  rw [← hv, ← hw]
  refine le_trans ?_ (le_ciSup ?_ ((a : ℂ) • v + (b : ℂ) • w))
  · simpa only [hF, hG, star_eq_conjTranspose] using
      payoff_mix_maximizer μ F G hP hT hP' hT' v w ha hb hMP hMT
  · exact ⟨_, by
      rintro _ ⟨z, rfl⟩
      exact weightedPayoff_le μ hY.posSemidef hS.posSemidef hMP hMT z⟩

end Papers.LowTotalDegree.RevisedTensor
