module

public import Papers.LowTotalDegree.BCSHalting.ALTReconstructClipping
public import Papers.LowTotalDegree.BCSHalting.ALTOrthogonalPieces
import Mathlib.Tactic

/-! The polar part in the actual physical rectangle. Algebraic
pseudoinverses of |v| and |v|² identify its support without any
rectangular complex SVD dependency. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTPolarSupport

open Matrix Round SlofstraSixRows ALTTraceCoverage ALTSpectralRankTrace ALTHermitianCoarea
open BaseSchmidtMismatch BaseSpectralLayer ALTOrthogonalPieces
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]
local notation "M" => Matrix d d ℂ

structure PolarSupport (v p q : M) where
  polar : unitary M
  support : M
  projection : IsProj support
  left_supported : p * ((polar : M) * support) = (polar : M) * support
  right_supported : support * q = support
  support_le : support ≤ q
  polar_abs : (polar : M) * CFC.abs v = v
  abs_left : support * CFC.abs v = CFC.abs v
  abs_right : CFC.abs v * support = CFC.abs v

theorem exists_polar_support (v p q : M) (hq : IsProj q)
    (hL : p * v = v) (hR : v * q = v) :
    Nonempty (PolarSupport v p q) := by
  obtain ⟨U, hU, _, _, _⟩ := Matrix.exists_unitary_polar_package v
  let A := CFC.abs v
  let hA : A.IsHermitian := Matrix.isHermitian_abs v
  let w := hA.eigenvalues
  let u := hA.eigenvectorUnitary
  have hSpec : A = basis u (weight w) := hA.spectral_theorem
  let b := supportBit w
  let s := basis u (weight b)
  have hb (i : d) : 0 ≤ b i := by
    unfold b supportBit
    split <;> norm_num
  have hb₂ (i : d) : b i * b i = b i := by
    unfold b supportBit
    split <;> norm_num
  have hbw (i : d) : b i * w i = w i := by
    by_cases h : w i = 0 <;> simp [b, supportBit, h]
  have hs : IsProj s := by
    refine ⟨(basis_weight_pos u b hb).isHermitian.eq, ?_⟩
    unfold s
    rw [← map_mul, weight_mul]
    simp_rw [hb₂]
  have hSA : s * A = A := by
    rw [hSpec]
    unfold s
    rw [← map_mul, weight_mul]
    simp_rw [hbw]
  have hAS : A * s = A := by
    rw [hSpec]
    unfold s
    rw [← map_mul, weight_mul]
    simp_rw [mul_comm (w _), hbw]
  let K := basis u (weight fun i => (w i)⁻¹)
  let L := basis u (weight fun i => (w i * w i)⁻¹)
  have hAK : A * K = s := by
    rw [hSpec]
    unfold K s
    rw [← map_mul, weight_mul]
    congr 2
    funext i
    by_cases h : w i = 0 <;> simp [b, supportBit, h]
  have hAL : A * A * L = s := by
    rw [hSpec]
    unfold L s
    rw [← map_mul, ← map_mul, weight_mul, weight_mul]
    congr 2
    funext i
    by_cases h : w i = 0
    · simp [b, supportBit, h]
    · simp only [b, supportBit, h, ite_false]
      exact mul_inv_cancel₀ (mul_ne_zero h h)
  have hStar : q * vᴴ = vᴴ := by
    simpa only [Matrix.conjTranspose_mul, hq.1] using congrArg Matrix.conjTranspose hR
  have hqA : q * (A * A) = A * A := by
    rw [Matrix.abs_mul_self, ← Matrix.mul_assoc, hStar]
  have hqs : q * s = s := by rw [← hAL, ← Matrix.mul_assoc, hqA]
  have hsq : s * q = s := by
    simpa only [Matrix.conjTranspose_mul, hs.1, hq.1] using congrArg Matrix.conjTranspose hqs
  have hUs : p * ((U : M) * s) = (U : M) * s := by
    rw [← hAK, ← Matrix.mul_assoc (U : M) A K, hU, ← Matrix.mul_assoc, hL]
  exact ⟨⟨U, s, hs, hUs, hsq, subprojection_le q s hq hs hqs, hU, hSA, hAS⟩⟩

end Papers.LowTotalDegree.BCSHalting.ALTPolarSupport
