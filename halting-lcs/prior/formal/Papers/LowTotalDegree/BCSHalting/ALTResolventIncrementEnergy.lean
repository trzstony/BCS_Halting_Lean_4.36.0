module

public import Papers.LowTotalDegree.BCSHalting.ALTResolventBoundary
public import Papers.LowTotalDegree.BCSHalting.ALTResolventFactor
import Mathlib.Tactic

/-! The actual projection-family resolvent increments satisfy the
unweighted Frobenius commutator bound of ALT Lemma 3.3. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTResolventIncrementEnergy

open Matrix ALTResolventFactor ALTPositiveResolventSteps ALTContractionLift
open EffectiveConjugationError ALTResolventBoundarySymmetry
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ
local notation "comm" => ALTResolventAlgebra.commutator
local notation "rslv" => ALTPositiveResolventSteps.resolvent

theorem comm_conjTranspose_norm (u : unitary Mat) (X : Mat) :
    ‖comm (u : Mat) Xᴴ‖ = ‖comm (u : Mat) X‖ := by
  have h := ALTResolventDoubledSymmetry.comm_adjoint_norm u X
  have he : comm (u : Mat) Xᴴ = -(comm (u : Mat)ᴴ X)ᴴ := by
    simp [ALTResolventAlgebra.commutator, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, neg_sub]
  rw [he, norm_neg, Matrix.frobenius_norm_conjTranspose, h]

theorem increment_comm_gram (lam : ℝ) (hL : 0 < lam) (S F : Mat) (u : unitary Mat)
    (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) :
    ‖comm (u : Mat) (increment lam S F)‖ ≤ 2 * ‖comm (u : Mat) (factor lam S F)‖ := by
  let X := factor lam S F
  have hEq := factor_gram lam hL S F hS hF hF₂
  have hX : (1 - X * Xᴴ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (by
    change factor lam S F * (factor lam S F)ᴴ ≤ 1
    rw [hEq]
    exact (increment_bounds lam hL S F hS hF).2))
  have hX' : (1 - Xᴴ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      opposite_contraction Xᴴ (by simpa only [ALTSignedMatrixFamily.Contraction,
        Matrix.conjTranspose_conjTranspose] using hX)
  rw [← hEq, ALTResolventAlgebra.commutator_mul]
  change ‖comm (u : Mat) X * Xᴴ + X * comm (u : Mat) Xᴴ‖ ≤ _
  have hBound := (norm_add_le (comm (u : Mat) X * Xᴴ) (X * comm (u : Mat) Xᴴ)).trans
    (add_le_add (right_contraction Xᴴ _ (by
      simpa only [Matrix.conjTranspose_conjTranspose] using hX'))
      (left_contraction X _ hX'))
  rw [comm_conjTranspose_norm, ← two_mul] at hBound
  exact hBound

theorem increment_comm_sq (lam : ℝ) (hL : 0 < lam) (hL' : lam ≤ 1) (S F : Mat)
    (u : unitary Mat) (hS : S.PosSemidef) (hF : F.PosSemidef) (hF₂ : F * F = F) :
    ‖comm (u : Mat) (increment lam S F)‖ ^ 2 ≤
      (18 / lam) * ‖comm (u : Mat) (rslv lam S) * F‖ ^ 2 +
      (32 / lam ^ 3) * ‖comm (u : Mat) F‖ ^ 2 := by
  let z := ‖comm (u : Mat) (rslv lam S) * F‖
  let e := ‖comm (u : Mat) F‖
  have hI : 1 ≤ lam⁻¹ := (one_le_inv₀ hL).2 hL'
  have hZ : (1 + (1 / 2) * lam⁻¹) * z ≤ ((3 / 2) * lam⁻¹) * z :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have he0 : lam⁻¹ ≤ lam⁻¹ ^ 2 := by
    nlinarith [mul_nonneg (inv_nonneg.mpr hL.le) (sub_nonneg.mpr hI)]
  have hE : (lam⁻¹ + lam⁻¹ ^ 2) * e ≤ (2 * lam⁻¹ ^ 2) * e :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hFct := (factor_comm_bound lam hL S F u hS hF hF₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add hZ hE) (Real.sqrt_nonneg _))
  have h := (increment_comm_gram lam hL S F u hS hF hF₂).trans
    (mul_le_mul_of_nonneg_left hFct (by norm_num : 0 ≤ (2 : ℝ)))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  set a : ℝ := ((3 / 2) * lam⁻¹) * z
  set b : ℝ := (2 * lam⁻¹ ^ 2) * e
  change ‖comm (u : Mat) (increment lam S F)‖ ^ 2 ≤ (2 * (√lam * (a + b))) ^ 2 at hs
  have hr : (2 * (√lam * (a + b))) ^ 2 = (4 * lam) * (a + b) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]
    ring
  rw [hr] at hs
  have hsq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  refine hs.trans ((mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * lam)).trans_eq ?_)
  change (4 * lam) * (2 * (a ^ 2 + b ^ 2)) = (18 / lam) * z ^ 2 + (32 / lam ^ 3) * e ^ 2
  dsimp [a, b]
  field_simp; ring

theorem increment_family_energy (lam : ℝ) (hL : 0 < lam) (hL' : lam ≤ 1) (m : ℕ)
    (F : ℕ → Mat) (hF : ∀ i, (F i).PosSemidef) (hF₂ : ∀ i, F i * F i = F i)
    (u : unitary Mat) :
    (∑ i ∈ Finset.range m, ‖comm (u : Mat) (increment lam (prefixSum F i) (F i))‖ ^ 2) ≤
      (5288 / lam ^ 4) * ∑ i ∈ Finset.range m, ‖comm (u : Mat) (F i)‖ ^ 2 := by
  let z (i : ℕ) := ‖comm (u : Mat) (rslv lam (prefixSum F i)) * F i‖
  let e (i : ℕ) := ‖comm (u : Mat) (F i)‖
  have hE := Finset.sum_le_sum (s := Finset.range m) fun i _ =>
    increment_comm_sq lam hL hL' _ _ u (prefixSum_pos F hF i) (hF i) (hF₂ i)
  change _ ≤ ∑ i ∈ Finset.range m, ((18 / lam) * z i ^ 2 + (32 / lam ^ 3) * e i ^ 2) at hE
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hE
  have hZ := ALTResolventBoundary.boundary lam hL hL' m F hF hF₂ u
  change (∑ i ∈ Finset.range m, z i ^ 2) ≤ (292 / lam ^ 3) * ∑ i ∈ Finset.range m, e i ^ 2 at hZ
  have hA : (18 / lam) * (292 / lam ^ 3) + 32 / lam ^ 3 ≤ 5288 / lam ^ 4 := by
    have he : (18 / lam) * (292 / lam ^ 3) + 32 / lam ^ 3 = (5256 + 32 * lam) / lam ^ 4 := by
      field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hE.trans ((add_le_add (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 18 / lam))
    le_rfl).trans ?_)
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Papers.LowTotalDegree.BCSHalting.ALTResolventIncrementEnergy
