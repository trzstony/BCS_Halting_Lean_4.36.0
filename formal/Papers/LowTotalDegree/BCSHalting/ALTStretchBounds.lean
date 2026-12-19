module

public import Papers.LowTotalDegree.BCSHalting.ALTPartitionStretch
public import Papers.LowTotalDegree.BCSHalting.EffectiveConjugationError
import Mathlib.Tactic

/-! Order and intertwining estimates for an actual diagonal stretch. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStretchBounds

open Matrix ALTPartitionStretch ALTProjectionThreshold EffectiveConjugationError
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

theorem weighted_star (E : j → Mat) (hE : Partition E) (a : j → ℝ) :
    (weighted E a)ᴴ = weighted E a := by
  change star (∑ i, a i • E i) = _
  simp [weighted, star_sum, Matrix.star_eq_conjTranspose, hE.hermitian]

theorem weighted_const (E : j → Mat) (hE : Partition E) (c : ℝ) :
    weighted E (fun _ => c) = c • (1 : Mat) := by
  unfold weighted
  rw [← Finset.smul_sum, hE.complete]

omit [Fintype n] [DecidableEq n] in
theorem weighted_sub (E : j → Mat) (a b : j → ℝ) :
    weighted E (fun i => a i - b i) = weighted E a - weighted E b := by
  simp only [weighted, sub_smul, Finset.sum_sub_distrib]

theorem weighted_nonneg (E : j → Mat) (hE : Partition E) (a : j → ℝ)
    (ha : ∀ i, 0 ≤ a i) : 0 ≤ weighted E a :=
  Matrix.nonneg_iff_posSemidef.mpr <| Matrix.posSemidef_sum _
    (fun i _ => (projection_pos _ (hE.hermitian i) (hE.idem i)).smul (ha i))

theorem weighted_le (E : j → Mat) (hE : Partition E) (a b : j → ℝ)
    (h : ∀ i, a i ≤ b i) : weighted E a ≤ weighted E b := by
  rw [← sub_nonneg, ← weighted_sub]
  exact weighted_nonneg E hE _ fun i => sub_nonneg.mpr (h i)

omit [DecidableEq n] in
theorem blockExp_comm (t : ℝ) (E : j → Mat) (a : j → ℝ) (V : Mat)
    (h : ∀ i, V * E i = E i * V) :
    V * blockExp t E a = blockExp t E a * V := by
  unfold blockExp weighted
  simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc, h]

theorem blockExp_gram_bounds (t : ℝ) (ht : 0 ≤ t) (E : j → Mat) (hE : Partition E)
    (a : j → ℝ) (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-t) ^ 2 • (1 : Mat) ≤ (blockExp t E a)ᴴ * blockExp t E a ∧
      (blockExp t E a)ᴴ * blockExp t E a ≤ Real.exp t ^ 2 • (1 : Mat) := by
  have hall (i : j) : Real.exp (-t) ≤ Real.exp (t * a i) ∧
      Real.exp (t * a i) ≤ Real.exp t := by
    constructor <;> apply Real.exp_le_exp.mpr
    · simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (ha i).1 ht
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha i).2 ht
  unfold blockExp
  rw [weighted_star E hE, weighted_mul E hE, ← weighted_const E hE, ← weighted_const E hE]
  constructor
  · apply weighted_le E hE
    intro i
    nlinarith [mul_nonneg (sub_nonneg.mpr (hall i).1)
      (add_nonneg (Real.exp_pos (-t)).le (Real.exp_pos (t * a i)).le)]
  · apply weighted_le E hE
    intro i
    nlinarith [mul_nonneg (sub_nonneg.mpr (hall i).2)
      (add_nonneg (Real.exp_pos (t * a i)).le (Real.exp_pos t).le)]

theorem blockStretch_gram_lower (t : ℝ) (ht : 0 ≤ t) (E : j → Mat) (hE : Partition E)
    (Y : Mat) (a : j → ℝ) (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-t) ^ 2 • (Yᴴ * Y) ≤ (blockStretch t E Y a)ᴴ * (blockStretch t E Y a) := by
  have h0 := Matrix.le_iff.mp (blockExp_gram_bounds t ht E hE a ha).1
  have h := h0.conjTranspose_mul_mul_same Y
  apply Matrix.le_iff.mpr
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at h
  unfold blockStretch
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

theorem blockExp_mul_bound (t : ℝ) (ht : 0 ≤ t) (E : j → Mat) (hE : Partition E)
    (a : j → ℝ) (ha : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) (X : Mat) :
    ‖blockExp t E a * X‖ ≤ Real.exp t * ‖X‖ := by
  let c := Real.exp t
  let W := blockExp t E a
  have hc : 0 < c := Real.exp_pos _
  have hW : (1 - (c⁻¹ • W)ᴴ * (c⁻¹ • W)).PosSemidef := by
    rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_smul_comm, ← pow_two]
    have h := smul_le_smul_of_nonneg_left (blockExp_gram_bounds t ht E hE a ha).2
      (by positivity : 0 ≤ c⁻¹ ^ 2)
    change c⁻¹ ^ 2 • (Wᴴ * W) ≤ c⁻¹ ^ 2 • (c ^ 2 • (1 : Mat)) at h
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_smul] at h
    exact Matrix.le_iff.mp h
  have hh := left_contraction (c⁻¹ • W) X hW
  rw [smul_mul_assoc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at hh
  exact (inv_mul_le_iff₀ hc).mp (by simpa only [mul_comm] using hh)

end Papers.LowTotalDegree.BCSHalting.ALTStretchBounds
