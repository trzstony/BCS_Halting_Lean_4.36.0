module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Variational matrix inverse forms used for the two penalties and the optimized score in
(M7)–(M9). In particular the coefficient used in completion of the square need only be positive
semidefinite if an optimizer is already known. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped ComplexOrder

variable {I : Type*} [Fintype I]

/-- Real part of the sesquilinear matrix form. -/
noncomputable def realForm (H : Matrix I I ℂ) (x y : I → ℂ) : ℝ :=
  (star x ⬝ᵥ (H *ᵥ y)).re

/-- The quadratic objective with linear vector `v`. -/
noncomputable def quadraticPayoff (H : Matrix I I ℂ) (v z : I → ℂ) : ℝ :=
  2 * (star z ⬝ᵥ v).re - realForm H z z

lemma realForm_symm {H : Matrix I I ℂ} (hH : H.IsHermitian) (x y : I → ℂ) :
    realForm H x y = realForm H y x := by
  unfold realForm
  simpa only [Complex.star_def, Complex.conj_re] using
    congrArg Complex.re (hH.star_dotProduct_mulVec_comm x y)

lemma complete_square {H : Matrix I I ℂ} (hH : H.IsHermitian) (x z : I → ℂ) :
    quadraticPayoff H (H *ᵥ x) z = realForm H x x - realForm H (z - x) (z - x) := by
  change 2 * realForm H z x - realForm H z z = _
  have h : realForm H (z - x) (z - x) =
      realForm H z z - realForm H z x - (realForm H x z - realForm H x x) := by
    simp only [realForm, Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub,
      Complex.sub_re]
    ring
  rw [h, realForm_symm hH x z]
  ring

lemma payoff_le_at_solution {H : Matrix I I ℂ} (hH : H.PosSemidef)
    {v x : I → ℂ} (hx : H *ᵥ x = v) (z : I → ℂ) :
    quadraticPayoff H v z ≤ realForm H x x := by
  rw [← hx, complete_square hH.isHermitian]
  have hn : 0 ≤ realForm H (z - x) (z - x) := by
    simpa only [realForm, RCLike.re_to_complex] using hH.re_dotProduct_nonneg (z - x)
  linarith

/-- A positive definite coefficient has the inverse-form optimizer used in the paper. -/
theorem payoff_sup_eq_inverse [DecidableEq I] {H : Matrix I I ℂ} (hH : H.PosDef)
    (v : I → ℂ) :
    (⨆ z : I → ℂ, quadraticPayoff H v z) = (star (H⁻¹ *ᵥ v) ⬝ᵥ v).re := by
  let x := H⁻¹ *ᵥ v
  have hx : H *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit),
      Matrix.one_mulVec]
  change (⨆ z : I → ℂ, quadraticPayoff H v z) = (star x ⬝ᵥ v).re
  have heq : quadraticPayoff H v x = realForm H x x := by
    rw [← hx, complete_square hH.isHermitian, sub_self]
    simp [realForm]
  have hr : realForm H x x = (star x ⬝ᵥ v).re := by rw [realForm, hx]
  rw [← hr]
  have hub : ∀ z, quadraticPayoff H v z ≤ realForm H x x :=
    payoff_le_at_solution hH.posSemidef hx
  refine le_antisymm (ciSup_le hub) ?_
  rw [← heq]
  exact le_ciSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hub z⟩ x

/-- Change the tensor variable in a quadratic payoff by congruence. This identity is used
with both a bijective change for (M9) and a rectangular change for (M13). -/
theorem payoff_congr {J : Type*} [Fintype J] (C : Matrix J I ℂ) (H : Matrix J J ℂ)
    (t : J → ℂ) (z : I → ℂ) :
    quadraticPayoff (Cᴴ * H * C) (Cᴴ *ᵥ t) z = quadraticPayoff H t (C *ᵥ z) := by
  have hd (u : J → ℂ) : star z ⬝ᵥ (Cᴴ *ᵥ u) = star (C *ᵥ z) ⬝ᵥ u := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  simp only [quadraticPayoff, realForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hd]

/-- Optimizing over the larger space bounds the rectangularly pulled back score (M13). -/
theorem payoff_sup_congr_le {J : Type*} [Fintype J]
    (C : Matrix J I ℂ) {H : Matrix J J ℂ} (hH : H.PosDef) (t : J → ℂ) :
    (⨆ z : I → ℂ, quadraticPayoff (Cᴴ * H * C) (Cᴴ *ᵥ t) z) ≤ (⨆ v, quadraticPayoff H t v) := by
  classical
  let w := H⁻¹ *ᵥ t
  have hw : H *ᵥ w = t := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit), Matrix.one_mulVec]
  have hbdd : BddAbove (Set.range (quadraticPayoff H t)) :=
    ⟨realForm H w w, by rintro _ ⟨v, rfl⟩; exact payoff_le_at_solution hH.posSemidef hw v⟩
  refine ciSup_le fun z => ?_
  rw [payoff_congr]
  exact le_ciSup hbdd (C *ᵥ z)

/-- For a surjective change of variables the same comparison is an equality (M9). -/
theorem payoff_sup_congr_eq {J : Type*} [Fintype J]
    (C : Matrix J I ℂ) (H : Matrix J J ℂ) (t : J → ℂ)
    (hC : Function.Surjective (fun z : I → ℂ => C *ᵥ z)) :
    (⨆ z : I → ℂ, quadraticPayoff (Cᴴ * H * C) (Cᴴ *ᵥ t) z) = (⨆ v, quadraticPayoff H t v) := by
  have hr :
      Set.range (quadraticPayoff (Cᴴ * H * C) (Cᴴ *ᵥ t)) = Set.range (quadraticPayoff H t) := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨C *ᵥ z, (payoff_congr C H t z).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨z, rfl⟩ := hC v
      exact ⟨z, payoff_congr C H t z⟩
  change sSup _ = sSup _
  rw [hr]

/-- The matrix-fraction function in the joint convexity argument. -/
noncomputable def inverseForm [DecidableEq I] (H : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star (H⁻¹ *ᵥ v) ⬝ᵥ v).re

lemma payoff_mix (H K : Matrix I I ℂ) (v w z : I → ℂ) (a b : ℝ) :
    quadraticPayoff ((a : ℂ) • H + (b : ℂ) • K) ((a : ℂ) • v + (b : ℂ) • w) z =
    a * quadraticPayoff H v z + b * quadraticPayoff K w z := by
  simp only [quadraticPayoff, realForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Joint convexity of `v* H⁻¹ v` in the linear vector and matrix. Applied to the
tensor-index matrices in (M7), this is the curvature of each inverse penalty. -/
theorem inverseForm_mix_le [DecidableEq I] {H K : Matrix I I ℂ}
    (hH : H.PosDef) (hK : K.PosDef) (v w : I → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : ((a : ℂ) • H + (b : ℂ) • K).PosDef) :
    inverseForm ((a : ℂ) • H + (b : ℂ) • K) ((a : ℂ) • v + (b : ℂ) • w) ≤
      a * inverseForm H v + b * inverseForm K w := by
  have hbound {A : Matrix I I ℂ} (hA : A.PosDef) (u z : I → ℂ) :
      quadraticPayoff A u z ≤ inverseForm A u := by
    let x := A⁻¹ *ᵥ u
    have hx : A *ᵥ x = u := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
        Matrix.one_mulVec]
    have hh := payoff_le_at_solution hA.posSemidef hx z
    rw [realForm, hx] at hh
    exact hh
  change (star (((a : ℂ) • H + (b : ℂ) • K)⁻¹ *ᵥ ((a : ℂ) • v + (b : ℂ) • w)) ⬝ᵥ
    ((a : ℂ) • v + (b : ℂ) • w)).re ≤ _
  rw [← payoff_sup_eq_inverse hM]
  refine ciSup_le fun z => ?_
  rw [payoff_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (hbound hH v z) ha)
    (mul_le_mul_of_nonneg_left (hbound hK w z) hb)

/-- Evaluate the inverse-form score on a diagonal positive coefficient. The squares are
the weights used in the reflected pair and four-position identities. -/
theorem inverseForm_diagonal [DecidableEq I] (d : I → ℝ) (hd : ∀ i, d i ≠ 0)
    (v : I → ℂ) :
    inverseForm (diagonal fun i => (d i : ℂ)) v =
      ∑ i, Complex.normSq (v i) / d i := by
  have hInv : (diagonal fun i => (d i : ℂ))⁻¹ =
      diagonal fun i => (((d i)⁻¹ : ℝ) : ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hOne : (fun i : I => (d i : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
      funext i
      norm_cast
      exact mul_inv_cancel₀ (hd i)
    rw [hOne, Matrix.diagonal_one]
  rw [inverseForm, hInv]
  simp only [dotProduct, Complex.re_sum, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hval : star ((((d i)⁻¹ : ℝ) : ℂ) * v i) * v i =
      (((d i)⁻¹ : ℝ) : ℂ) * (star (v i) * v i) := by
    rw [star_mul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hval, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Continuity of the optimized score on an arbitrary parameter space on which all
coefficients are positive definite. No uniform eigenvalue lower bound is assumed. -/
theorem continuous_inverseForm [DecidableEq I] {E : Type*} [TopologicalSpace E]
    {H : E → Matrix I I ℂ} {v : E → I → ℂ} (hcH : Continuous H) (hcv : Continuous v)
    (hH : ∀ e, (H e).PosDef) : Continuous (fun e => inverseForm (H e) (v e)) := by
  have hinv : Continuous (fun e => (H e)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun e => ?_
    refine (continuousAt_matrix_inv _ ?_).comp hcH.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det (H e)).mp (hH e).isUnit).ne_zero
  have hmul : Continuous (fun e => (H e)⁻¹ *ᵥ v e) := hinv.matrix_mulVec hcv
  exact Complex.continuous_re.comp ((continuous_star.comp hmul).dotProduct hcv)

end Papers.LowTotalDegree.RevisedTensor
