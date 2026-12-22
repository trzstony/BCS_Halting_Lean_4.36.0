module
public import Papers.LowTotalDegree.BCSHalting.TracialCenterSpectralCovariance
public import Papers.LowTotalDegree.BCSHalting.CenterWalkSmoothing
public import Papers.LowTotalDegree.BCSHalting.TracialActionGeometry
import Mathlib.Tactic

/-! A real center lift of a conjugated contraction can be taken inside
the exact coefficient box by applying the actual finite trace
conditional mean to that contraction. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CenterExactBoundedLift
open Filter Matrix Finset CenterSignRounding CenterCoefficientBall CenterWalkSmoothing
open PolarCornerError SlofstraSixRows ALTMatrixSmoothing
open TracialMatrixQuotient TracialQuotientAction TracialActionGeometry
open TracialCenterSpectralCovariance
open scoped Topology Matrix.Norms.Frobenius

variable {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
local notation "D" => Matrix n n ℂ

theorem abs_coeff_le_of_contract (A : Atoms J n) (X : D)
    (hX : ∀ Y : D, ‖X * Y‖ ≤ ‖Y‖) (j : J) : |coeff A X j| ≤ 1 := by
  have htrace : Matrix.trace ((A.p j)ᴴ * (X * A.p j)) = Matrix.trace (A.p j * X) := by
    rw [(A.hermitian j).eq, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (A.p j * X) (A.p j), ← Matrix.mul_assoc, p_sq]
  have hnorm : ‖X * A.p j‖ ^ 2 ≤ weight A j := by
    rw [← norm_sq_p]
    exact pow_le_pow_left₀ (norm_nonneg _) (hX (A.p j)) _
  have hupper : (Matrix.trace (A.p j * X)).re ≤ weight A j := by
    have h := sq_nonneg ‖X * A.p j - A.p j‖
    rw [square_difference, norm_sq_p, htrace] at h
    linarith only [h, hnorm]
  have hlower : -weight A j ≤ (Matrix.trace (A.p j * X)).re := by
    have h := sq_nonneg ‖X * A.p j - (-A.p j)‖
    rw [square_difference, norm_neg, norm_sq_p,
      Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, htrace] at h
    linarith only [h, hnorm]
  by_cases hj : weight A j = 0
  · simp [coeff, hj]
  · have hp := lt_of_le_of_ne (weight_nonneg A j) (Ne.symm hj)
    rw [coeff, abs_div, abs_of_nonneg hp.le, div_le_iff₀ hp, one_mul]
    exact abs_le.mpr ⟨hlower, hupper⟩

theorem conj_contracts (A : Atoms J n) (U : unitary D) (f : J → ℝ) (hf : ∀ j, |f j| ≤ 1)
    (Y : D) : ‖conjMap U (form A f) * Y‖ ≤ ‖Y‖ := by
  rw [conjMap_apply, mul_assoc, mul_assoc, frobenius_unitary_mul]
  exact (form_left_contraction A f hf _).trans_eq (frobenius_unitary_mul (star U) Y)

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
variable (dim : ℕ → ℕ) (l : Filter ℕ)
variable (A : ∀ i, Atoms (J₀ i) (Fin (dim i)))
variable (U : TracialUnitaryQuotient.Seqs dim)

theorem coefficient_conj_vanishes (f a : ∀ i, J₀ i → ℝ)
    (hf : ∀ i j, |f i j| ≤ 1) (ha : ∀ i j, |a i j| ≤ 1)
    (hEq : inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
        (q dim l (ofCoefficients dim A f hf)) = q dim l (ofCoefficients dim A a ha)) :
    Tendsto (fun i => norm₂ dim i (conjMap (U i) (form (A i) (f i)) -
      form (A i) (a i))) l (𝓝 0) := by
  rw [exactAction_mk_apply] at hEq
  let C : BSeq dim :=
    unitaryMatrix dim U * ofCoefficients dim A f hf * unitaryMatrix dim U⁻¹
  let D₀ : BSeq dim := ofCoefficients dim A a ha
  have hs := (q_eq_iff dim l C D₀).1 hEq
  have hC (i : ℕ) : C.val i = conjMap (U i) (form (A i) (f i)) := by
    rw [conjMap_apply]
    have hInv : ((U⁻¹ i).val : M dim i) = (U i).valᴴ := by
      change ((U i)⁻¹).val = _
      rw [← Unitary.star_eq_inv]
      rfl
    calc
      _ = (U i).val * form (A i) (f i) * (U⁻¹ i).val := rfl
      _ = _ := congrArg (fun W : M dim i => (U i).val * form (A i) (f i) * W) hInv
  have hD (i : ℕ) : D₀.val i = form (A i) (a i) := rfl
  exact hs.congr' (Eventually.of_forall fun i => by rw [hC i, hD i])

theorem exact_coefficient_lift (f : ∀ i, J₀ i → ℝ) (hf : ∀ i j, |f i j| ≤ 1)
    (a : ∀ i, J₀ i → ℝ)
    (hNear : Tendsto (fun i => norm₂ dim i (conjMap (U i) (form (A i) (f i)) -
      form (A i) (a i))) l (𝓝 0)) :
    ∃ (b : ∀ i, J₀ i → ℝ) (hb : ∀ i j, |b i j| ≤ 1),
      inner (embedUnits dim l (TracialUnitaryQuotient.q l dim U))
        (q dim l (ofCoefficients dim A f hf)) = q dim l (ofCoefficients dim A b hb) := by
  let b (i : ℕ) := coeff (A i) (conjMap (U i) (form (A i) (f i)))
  have hb (i : ℕ) (j : J₀ i) : |b i j| ≤ 1 :=
    abs_coeff_le_of_contract (A i) _ (conj_contracts (A i) (U i) (f i) (hf i)) j
  refine ⟨b, hb, ?_⟩
  rw [exactAction_mk_apply]
  apply (q_eq_iff dim l _ _).2
  have h : Tendsto (fun i => norm₂ dim i
    (conjMap (U i) (form (A i) (f i)) - center (A i) (conjMap (U i) (form (A i) (f i)))))
      l (𝓝 0) := by
    apply tendsto_const_nhds.squeeze hNear (fun i => norm₂_nonneg dim i _)
    intro i
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (center_nearest (A i) (conjMap (U i) (form (A i) (f i))) (a i))
  exact h

end Papers.LowTotalDegree.BCSHalting.CenterExactBoundedLift
