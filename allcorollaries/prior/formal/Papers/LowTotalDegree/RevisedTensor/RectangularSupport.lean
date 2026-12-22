module

public import Papers.LowTotalDegree.RevisedTensor.SupportCompression
import Mathlib.Tactic

/-! Compress a rectangular pure state to its positive Schmidt support. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped ComplexOrder MatrixOrder

variable {N H L : Type*} [Fintype N] [Fintype H] [Fintype L]

/-- Given a support frame for the right density, build the matching left frame. -/
theorem rectangular_support {Z : Matrix N H ℂ}
    {J : Matrix H L ℂ} [DecidableEq L] (hJ : Jᴴ * J = 1)
    {T : Matrix L L ℂ} (hT : T.PosDef) (hrep : Zᴴ * Z = J * T * Jᴴ) :
    ∃ (V : Matrix N L ℂ) (X : Matrix L L ℂ), Vᴴ * V = 1 ∧ X.PosDef ∧
      X * X = T ∧ Z = V * X * Jᴴ := by
  let X := CFC.sqrt T
  have hs : X * X = T := CFC.sqrt_mul_sqrt_self _ hT.posSemidef.nonneg
  have hdet : IsUnit X.det := by
    have hu : IsUnit T := hT.isUnit
    rw [← hs, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hx : X.PosDef := (CFC.sqrt_nonneg T).posSemidef.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det X).mpr hdet)
  let K := X⁻¹
  have hk : K.IsHermitian := hx.posSemidef.inv.isHermitian
  have hd := (Matrix.isUnit_iff_isUnit_det X).mp hx.isUnit
  have hKX : K * X = 1 := Matrix.nonsing_inv_mul X hd
  have hXK : X * K = 1 := Matrix.mul_nonsing_inv X hd
  let V := Z * J * K
  have hT' : Jᴴ * (Zᴴ * Z) * J = T := by
    rw [hrep]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, Matrix.mul_one]
  have hV : Vᴴ * V = 1 := by
    have hmul : Vᴴ * V = K * (Jᴴ * (Zᴴ * Z) * J) * K := by
      simp only [V, Matrix.conjTranspose_mul, hk.eq, Matrix.mul_assoc]
    rw [hmul, hT', ← hs, ← Matrix.mul_assoc K X, hKX, Matrix.one_mul, hXK]
  have hR : (Z * J * Jᴴ)ᴴ * (Z * J * Jᴴ) = Zᴴ * Z := by
    conv_rhs => rw [hrep]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Zᴴ Z, hrep]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hC : (Z * J * Jᴴ)ᴴ * Z = Zᴴ * Z := by
    conv_rhs => rw [hrep]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hrep]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have he : Z * J * Jᴴ = Z := by
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, hR, hC]
    rw [show Zᴴ * (Z * J * Jᴴ) = Zᴴ * Z from by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose hC]
    simp only [sub_self]
  refine ⟨V, X, hV, hx, hs, ?_⟩
  simpa only [V, Matrix.mul_assoc (Z * J) K X, hKX, Matrix.mul_one] using he.symm

/-- The compression preserves every bilateral joint moment, even for effects
which send vectors outside the support. -/
theorem rectangular_compress_moment
    (V : Matrix N L ℂ) (X : Matrix L L ℂ) (J : Matrix H L ℂ) (hx : X.IsHermitian)
    (M : Matrix N N ℂ) (B : Matrix H H ℂ) :
    ((V * X * Jᴴ)ᴴ * M * (V * X * Jᴴ) * B).trace =
      (X * (Vᴴ * M * V) * X * (Jᴴ * B * J)).trace := by
  let T := X * Vᴴ * M * V * X * Jᴴ * B
  calc
    _ = (J * T).trace := by
      simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hx.eq,
        Matrix.mul_assoc]
    _ = (T * J).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [T, Matrix.mul_assoc]

theorem support_complement_psd [DecidableEq N] [DecidableEq L]
    (J : Matrix N L ℂ) (hJ : Jᴴ * J = 1) :
    (1 - J * Jᴴ).PosSemidef := by
  let P := J * Jᴴ
  have hP : P.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose J).isHermitian
  have hP2 : P * P = P := by
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hQ : (1 - P : Matrix N N ℂ).IsHermitian := Matrix.isHermitian_one.sub hP
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rwa [hQ.eq, hQ2] at h

variable {O : Type*} [Fintype O]

open scoped Classical in
/-- Extend an effect family by placing the orthogonal complement on one outcome. -/
noncomputable def extendSupport [DecidableEq N] (J : Matrix N L ℂ)
    (P : O → Matrix L L ℂ) (o₀ o : O) : Matrix N N ℂ :=
  J * P o * Jᴴ + if o = o₀ then 1 - J * Jᴴ else 0

theorem extendSupport_isPOVM [DecidableEq N] [DecidableEq L]
    (J : Matrix N L ℂ) (hJ : Jᴴ * J = 1) (P : O → Matrix L L ℂ)
    (hP : Comparison.IsPOVM P) (o₀ : O) :
    Comparison.IsPOVM (extendSupport J P o₀) := by
  refine ⟨?_, ?_⟩
  · intro o
    unfold extendSupport
    refine ((hP.1 o).mul_mul_conjTranspose_same J).add ?_
    split_ifs
    · exact support_complement_psd J hJ
    · exact Matrix.PosSemidef.zero
  · classical
    have hs : (∑ o : O, if o = o₀ then 1 - J * Jᴴ else 0) = 1 - J * Jᴴ := by
      exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (Finset.mem_univ _))
    simp only [extendSupport, Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
      hP.2, Matrix.mul_one, hs]
    abel

omit [Fintype O] in
theorem extendSupport_compress [DecidableEq N] [DecidableEq L]
    (J : Matrix N L ℂ) (hJ : Jᴴ * J = 1) (P : O → Matrix L L ℂ)
    (o₀ o : O) :
    Jᴴ * extendSupport J P o₀ o * J = P o := by
  have h0 : Jᴴ * (1 - J * Jᴴ) * J = 0 := by
    simp only [Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have h1 : Jᴴ * (J * P o * Jᴴ) * J = P o := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, Matrix.mul_one]
  unfold extendSupport
  rw [Matrix.mul_add, Matrix.add_mul, h1]
  split_ifs
  · rw [h0, add_zero]
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]

end Papers.LowTotalDegree.RevisedTensor
