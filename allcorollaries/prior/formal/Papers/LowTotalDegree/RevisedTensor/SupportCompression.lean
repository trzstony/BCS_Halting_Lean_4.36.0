module

public import Papers.LowTotalDegree.RevisedTensor.ConcreteDefect
import Mathlib.Tactic

/-! Exact compression identities used when a positive coefficient matrix is singular. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H Q A : Type*} [Fintype N] [Fintype H] [Fintype Q] [Fintype A]

theorem support_trace [DecidableEq H] (J : Matrix N H ℂ) (hJ : Jᴴ * J = 1)
    (T : Matrix H H ℂ) : (J * T * Jᴴ).trace = T.trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hJ, Matrix.mul_one]

omit [Fintype H] in
theorem support_compress_povm [Finite H] [DecidableEq H] [DecidableEq N] (J : Matrix N H ℂ)
    (hJ : Jᴴ * J = 1) (B : A → Matrix N N ℂ) (hB : Comparison.IsPOVM B) :
    Comparison.IsPOVM fun a => Jᴴ * B a * J := by
  let _ := Fintype.ofFinite H
  refine ⟨fun a => (hB.1 a).conjTranspose_mul_mul_same J, ?_⟩
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hB.2, Matrix.mul_one, hJ]

theorem support_square [DecidableEq H] (J : Matrix N H ℂ) (hJ : Jᴴ * J = 1)
    (T : Matrix H H ℂ) : (J * T * Jᴴ) * (J * T * Jᴴ) = J * (T * T) * Jᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

theorem support_defect [DecidableEq H] (J : Matrix N H ℂ) (hJ : Jᴴ * J = 1)
    (T : Matrix H H ℂ) (hT : T.IsHermitian)
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) :
    blockDefect p M (J * T * Jᴴ) =
      blockDefect p (fun x a => Jᴴ * M x a * J) T := by
  have hstar : (J * T * Jᴴ)ᴴ = J * T * Jᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.eq,
      Matrix.mul_assoc]
  unfold blockDefect hsSquare
  rw [hstar, hT.eq, support_square J hJ, support_trace J hJ]
  congr 1
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  refine sum_congr rfl fun a _ => congrArg Complex.re ?_
  let V := T * Jᴴ * M x a * J * T * Jᴴ * M x a
  calc
    _ = (J * V).trace := by simp only [V, Matrix.mul_assoc]
    _ = (V * J).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [V, Matrix.mul_assoc]

theorem support_realForm (J : Matrix N H ℂ) (T : Matrix N N ℂ) (v w : H → ℂ) :
    realForm T (J *ᵥ v) (J *ᵥ w) = realForm (Jᴴ * T * J) v w := by
  simp only [realForm, star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem blockDefect_real_smul (p : Q → ℝ) (M : Q → A → Matrix N N ℂ)
    (r : ℝ) (T : Matrix N N ℂ) :
    blockDefect p M ((r : ℂ) • T) = r ^ 2 * blockDefect p M T := by
  have hr (z : ℂ) : (((r : ℂ) * (r : ℂ)) * z).re = r ^ 2 * z.re := by
    rw [← Complex.ofReal_mul]
    simp [Complex.mul_re, pow_two]
  simp only [blockDefect, hsSquare, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, hr, ← Finset.mul_sum, mul_sub]
  simp only [mul_assoc, Finset.mul_sum]
  simp only [mul_left_comm (p _) (r ^ 2)]

open scoped Classical in
/-- Remove zero eigenvalues without changing the positive coefficient matrix. -/
theorem positive_support_decomposition [DecidableEq N] {X : Matrix N N ℂ}
    (hX : X.PosSemidef) :
    ∃ (J : Matrix N {i // 0 < hX.isHermitian.eigenvalues i} ℂ)
      (T : Matrix {i // 0 < hX.isHermitian.eigenvalues i}
        {i // 0 < hX.isHermitian.eigenvalues i} ℂ),
      Jᴴ * J = 1 ∧ T.PosDef ∧ X = J * T * Jᴴ := by
  let U : Matrix N N ℂ := hX.isHermitian.eigenvectorUnitary
  let v := hX.isHermitian.eigenvalues
  let H := {i // 0 < v i}
  let J : Matrix N H ℂ := U.submatrix id Subtype.val
  let T : Matrix H H ℂ := diagonal fun i => (v i.val : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hT : T.PosDef := Matrix.PosDef.diagonal fun (i : H) =>
    Complex.pos_iff.mpr ⟨i.2, Complex.ofReal_im (v i.val)⟩
  refine ⟨J, T, ?_, hT, ?_⟩
  · ext i j
    have hv := congrFun (congrFun hu i.val) j.val
    change (Jᴴ * J) i j = _
    rw [show (Jᴴ * J) i j = (Uᴴ * U) i.val j.val from rfl, hv]
    simp only [Matrix.one_apply, Subtype.coe_inj]
  · have hdiag : X = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := by
      rw [hX.isHermitian.spectral_theorem]
      rfl
    refine hdiag.trans ?_
    ext i j
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [T, Matrix.mul_diagonal, Matrix.conjTranspose_apply, J, Matrix.submatrix_apply, id_eq]
    let g (k : N) := U i k * (v k : ℂ) * star (U j k)
    calc
      (∑ k, g k) = ∑ k ∈ univ.filter (fun k => 0 < v k), g k := by
        symm
        refine Finset.sum_filter_of_ne fun k _ hne => ?_
        by_contra hk
        have hz : v k = 0 := le_antisymm (le_of_not_gt hk) (hX.eigenvalues_nonneg k)
        exact hne (by simp [g, hz])
      _ = ∑ k : H, g k.val := Finset.sum_subtype _ (by simp) g

end Papers.LowTotalDegree.RevisedTensor
