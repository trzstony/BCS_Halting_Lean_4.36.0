module

public import Papers.LowTotalDegree.BCSHalting.BaseCompressedSign
public import Papers.LowTotalDegree.BCSHalting.BaseSpectralCutEstimate
import Mathlib.Tactic

/-! The isometry onto a diagonal spectral cut and the two equal
off-diagonal blocks of a commutator with a self-adjoint matrix. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseCutIsometry

open Finset Matrix BaseSpectralLayer BaseSpectralCutEstimate
open Papers.LowTotalDegree.Dilation
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

variable {n : Type} [Fintype n] [DecidableEq n]

def embed (S : Finset n) : Matrix n S ℂ := fun i j => if i = j.val then 1 else 0

theorem embed_isometry (S : Finset n) : (embed S)ᴴ * embed S = 1 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single j.val]
  · by_cases he : j = k
    · subst k
      simp [embed]
    · have he' : j.val ≠ k.val := fun h => he (Subtype.ext h)
      simp [embed, he, he']
  · intro x _ hx
    simp [embed, hx]
  · simp

omit [Fintype n] in
theorem embed_range (S : Finset n) : embed S * (embed S)ᴴ = cut S := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : S)]
    · simp [embed, cut, BaseSchmidtMismatch.weight, bit, Matrix.diagonal_apply, hi, eq_comm]
    · intro x _ hx
      have hh : i ≠ x.val := fun h => hx (Subtype.ext h.symm)
      simp [embed, hh]
    · simp
  · have he (u : S) : i ≠ u.val := fun h => hi (h.symm ▸ u.property)
    simp [embed, he, cut, BaseSchmidtMismatch.weight, bit, Matrix.diagonal_apply, hi]

theorem hs_sq_eq_frob_sq (X : Matrix n n ℂ) : ‖hs X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [hs_norm_sq, SlofstraSixRows.frobenius_eq_sqrt_trace, Real.sq_sqrt]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

variable {k : Type} [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
theorem hs_mul_adjoint_isometry_sq (E : Matrix n k ℂ) (hE : Eᴴ * E = 1)
    (A : Matrix n k ℂ) : ‖hs (A * Eᴴ)‖ ^ 2 = ‖hs A‖ ^ 2 := by
  rw [hs_norm_sq, hs_norm_sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  calc
    _ = Matrix.trace ((E * (Aᴴ * A)) * Eᴴ) := by congr 1; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᴴ * A) := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE,
      Matrix.one_mul]

/-- The manuscript's squared norm on the chosen subspace is bounded by
the squared Frobenius commutator with its range projection. -/
theorem compressed_sign_cut (S : Finset n) (X : Matrix n n ℂ)
    (hX : Xᴴ = X) (hX₂ : X * X = 1) :
    ∃ Z : Matrix S S ℂ, Zᴴ = Z ∧ Z * Z = 1 ∧
      ‖hs (X * embed S - embed S * Z)‖ ^ 2 ≤ ‖X * cut S - cut S * X‖ ^ 2 := by
  let E := embed S
  let P := cut S
  let R := (1 - P) * X * P
  let L := (1 - P) * X * E
  have hE : Eᴴ * E = 1 := embed_isometry S
  have hEP : E * Eᴴ = P := embed_range S
  have hP : Pᴴ = P := cut_hermitian S
  have hP₂ : P * P = P := cut_idempotent S
  have hR : Rᴴ = P * X * (1 - P) := by
    simp only [R, Matrix.conjTranspose_mul, hP, hX, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.mul_assoc]
  have hR₂ : R * R = 0 := by
    change ((1 - P) * X * P) * ((1 - P) * X * P) = 0
    calc
      _ = ((1 - P) * X) * (P * (1 - P)) * X * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one, hP₂, sub_self, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]
  have hR₂' : Rᴴ * Rᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hR₂
  have hEq : X * P - P * X = R - Rᴴ := by
    rw [hR]
    simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  have hNorm : ‖X * P - P * X‖ ^ 2 = 2 * ‖hs R‖ ^ 2 := by
    rw [← hs_sq_eq_frob_sq, hEq, hs_norm_sq, hs_norm_sq, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hR₂, hR₂', sub_zero, zero_sub, sub_neg_eq_add,
      Matrix.trace_add, Matrix.trace_mul_comm R, Complex.add_re, two_mul]
  have hL : ‖hs R‖ ^ 2 = ‖hs L‖ ^ 2 := by
    have hh : R = L * Eᴴ := by
      change (1 - P) * X * P = (1 - P) * X * E * Eᴴ
      rw [Matrix.mul_assoc ((1 - P) * X) E Eᴴ, hEP]
    rw [hh, hs_mul_adjoint_isometry_sq E hE]
  obtain ⟨Z, hZ, hZ₂, hb⟩ := BaseCompressedSign.exists_compressed_sign E hE X hX hX₂
  refine ⟨Z, hZ, hZ₂, ?_⟩
  change ‖hs (X * E - E * Z)‖ ^ 2 ≤ ‖X * P - P * X‖ ^ 2
  rw [hEP] at hb
  exact hb.trans_eq ((hNorm.trans (congrArg (2 * ·) hL)).symm)

end Papers.LowTotalDegree.BCSHalting.BaseCutIsometry
