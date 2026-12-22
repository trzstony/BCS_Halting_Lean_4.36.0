module

public import Papers.LowTotalDegree.Dilation
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Sign rounding on the selected subspace. The proof uses the spectral
theorem for one Hermitian compression at a time and records the same
dimension-free leakage bound as the manuscript. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseCompressedSign

open Matrix Unitary Finset Papers.LowTotalDegree.Dilation
open scoped ComplexOrder BigOperators

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

private def sgn (x : ℝ) : ℂ := if 0 ≤ x then 1 else -1

private theorem sgn_star (x : ℝ) : star (sgn x) = sgn x := by unfold sgn; split <;> norm_num

private theorem sgn_sq (x : ℝ) : sgn x * sgn x = 1 := by unfold sgn; split <;> norm_num

private theorem sgn_mul_re {x : ℝ} (hx : x ^ 2 ≤ 1) : x ^ 2 ≤ ((x : ℂ) * sgn x).re := by
  have ha : |x| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]
    simpa only [one_pow] using hx
  have hb : x ^ 2 ≤ |x| := by
    have ht := mul_le_mul_of_nonneg_left ha (abs_nonneg x)
    simpa only [← pow_two, sq_abs, mul_one] using ht
  by_cases h : 0 ≤ x
  · simpa [sgn, h, abs_of_nonneg h] using hb
  · simpa [sgn, h, abs_of_neg (lt_of_not_ge h)] using hb

/-- Choose spectral sign +1 at zero and otherwise the sign of each
eigenvalue. A Hermitian contraction then has quadratic form comparison
`Tr(C²) ≤ Re Tr(C sign(C))`. -/
theorem exists_sign_trace_ge (C : Matrix k k ℂ) (hC : C.IsHermitian)
    (hPos : (1 - C * C).PosSemidef) :
    ∃ Z : Matrix k k ℂ, Zᴴ = Z ∧ Z * Z = 1 ∧
      (Matrix.trace (C * C)).re ≤ (Matrix.trace (C * Z)).re := by
  let U := hC.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ _ U
  let f (i : k) : ℂ := (hC.eigenvalues i : ℂ)
  let dC := Matrix.diagonal f
  have he : C = F dC := hC.spectral_theorem
  let dZ := Matrix.diagonal (fun i => sgn (hC.eigenvalues i))
  have hZs : star dZ = dZ := by
    change dZᴴ = dZ
    dsimp only [dZ]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    exact funext fun i => sgn_star (hC.eigenvalues i)
  have hZ₂ : dZ * dZ = 1 := by
    simp only [dZ, Matrix.diagonal_mul_diagonal, sgn_sq, Matrix.diagonal_one]
  have hP' : (F (1 - dC * dC)).PosSemidef := by
    rwa [map_sub, map_one, map_mul, ← he]
  have hPd : (1 - dC * dC).PosSemidef := by
    have hh : ((U : Matrix k k ℂ) * (1 - dC * dC) * star (U : Matrix k k ℂ)).PosSemidef :=
      hP'
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U))).mp hh
  have hE (i : k) : (hC.eigenvalues i) ^ 2 ≤ 1 := by
    have hh := hPd.diag_nonneg (i := i)
    have h_i : 0 ≤ (1 : Matrix k k ℂ) i i - f i * f i := by
      simpa only [dC, Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.diagonal_apply_eq]
        using hh
    have hre := (Complex.nonneg_iff.mp h_i).1
    simp only [Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, f, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    linarith only [hre]
  have hTrace (A : Matrix k k ℂ) : Matrix.trace (F A) = Matrix.trace A := by
    change Matrix.trace ((U : Matrix k k ℂ) * A * star (U : Matrix k k ℂ)) = _
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  refine ⟨F dZ, ?_, ?_, ?_⟩
  · change star (F dZ) = F dZ
    rw [← map_star, hZs]
  · rw [← map_mul, hZ₂, map_one]
  · rw [he, ← map_mul, ← map_mul, hTrace, hTrace]
    simp only [dC, dZ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [pow_two, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] using sgn_mul_re (hE i)

/-- The square leakage identity for a Hermitian involution compressed to an
isometric copy of a subspace. -/
theorem leakage_gram (E : Matrix n k ℂ) (hE : Eᴴ * E = 1)
    (X : Matrix n n ℂ) (hX : Xᴴ = X) (hX₂ : X * X = 1) :
    let C := Eᴴ * X * E
    let L := (1 - E * Eᴴ) * X * E
    Lᴴ * L = 1 - C * C := by
  let C := Eᴴ * X * E
  have hC : Cᴴ = C := by simp only [C, Matrix.conjTranspose_mul, hX,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hL : (1 - E * Eᴴ) * X * E = X * E - E * C := by
    simp only [Matrix.sub_mul, Matrix.one_mul, C, Matrix.mul_assoc]
  have hXX : (X * E)ᴴ * (X * E) = 1 := by
    rw [Matrix.conjTranspose_mul, hX, Matrix.mul_assoc, ← Matrix.mul_assoc X X E, hX₂,
      Matrix.one_mul, hE]
  have hXC : (X * E)ᴴ * (E * C) = C * C := by
    rw [Matrix.conjTranspose_mul, hX]
    simp only [C, Matrix.mul_assoc]
  have hCX : (E * C)ᴴ * (X * E) = C * C := by
    rw [Matrix.conjTranspose_mul, hC]
    simp only [C, Matrix.mul_assoc]
  have hCC : (E * C)ᴴ * (E * C) = C * C := by
    rw [Matrix.conjTranspose_mul, hC, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E C, hE,
      Matrix.one_mul]
  change ((1 - E * Eᴴ) * X * E)ᴴ * ((1 - E * Eᴴ) * X * E) = 1 - C * C
  rw [hL]
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hXX, hXC, hCX, hCC]
  abel

/-- Exact sign rounding on the selected subspace, with squared error at
most twice the squared leakage into its orthogonal complement. -/
theorem exists_compressed_sign (E : Matrix n k ℂ) (hE : Eᴴ * E = 1)
    (X : Matrix n n ℂ) (hX : Xᴴ = X) (hX₂ : X * X = 1) :
    ∃ Z : Matrix k k ℂ, Zᴴ = Z ∧ Z * Z = 1 ∧
      ‖hs (X * E - E * Z)‖ ^ 2 ≤ 2 * ‖hs ((1 - E * Eᴴ) * X * E)‖ ^ 2 := by
  let C := Eᴴ * X * E
  have hC : C.IsHermitian := by
    change Cᴴ = C
    simp only [C, Matrix.conjTranspose_mul, hX, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hP : (1 - C * C).PosSemidef := by
    rw [← leakage_gram E hE X hX hX₂]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨Z, hZ, hZ₂, htrace⟩ := exists_sign_trace_ge C hC hP
  refine ⟨Z, hZ, hZ₂, ?_⟩
  rw [Dilation.sign_expansion hE hX hX₂ hZ hZ₂, hs_norm_sq, leakage_gram E hE X hX hX₂]
  simp only [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re]
  linarith

end Papers.LowTotalDegree.BCSHalting.BaseCompressedSign
