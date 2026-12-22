module

public import Papers.LowTotalDegree.RevisedTensor.SupportCompression
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! A nonzero rank-one extraction drops the rank of the residual (Section 4). -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N]

theorem rank_lt_of_annihilates {A : Matrix N N ℂ} {v : N → ℂ}
    (hv : v ≠ 0) (h : A *ᵥ v = 0) : A.rank < Fintype.card N := by
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hh
    have hm : v ∈ LinearMap.ker A.mulVecLin := h
    rw [hh, Submodule.mem_bot] at hm
    exact hv hm
  have hp : 0 < Module.finrank ℂ (LinearMap.ker A.mulVecLin) :=
    Nat.pos_of_ne_zero fun hz => hk (Submodule.finrank_eq_zero.mp hz)
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = _ at hd
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ N)] at hd
  omega

theorem unit_outer_complement [DecidableEq N] (v : N → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    (1 - vecMulVec v (star v)).PosSemidef ∧
      (1 - vecMulVec v (star v)).rank < Fintype.card N := by
  let P := vecMulVec v (star v)
  have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hP2 : P * P = P := by
    simp only [P, Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
  have hQ : (1 - P : Matrix N N ℂ).IsHermitian :=
    Matrix.isHermitian_one.sub hP.isHermitian
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  have hv0 : v ≠ 0 := by
    intro he
    simp [he] at hv
  refine ⟨?_, rank_lt_of_annihilates hv0 ?_⟩
  · have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rwa [hQ.eq, hQ2] at h
  · simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hv,
      MulOpposite.op_one, one_smul, sub_self]

variable {H : Type*} [Fintype H] [DecidableEq H]

theorem unit_outer_complement_scaled (w : H → ℂ) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (1 - (r : ℂ) • vecMulVec w (star w)).PosSemidef ∧
      (1 - (r : ℂ) • vecMulVec w (star w)).rank < Fintype.card H := by
  let b := (star w ⬝ᵥ w).re
  have hb : 0 < b := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hw)).1
  have hbre : (b : ℂ) = star w ⬝ᵥ w := by
    exact Complex.ext (Complex.ofReal_re b)
      ((Complex.ofReal_im b).trans (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hw)).2)
  let a := (√b)⁻¹
  have ha : a ^ 2 * b = 1 := by
    rw [show a = (√b)⁻¹ from rfl, inv_pow, Real.sq_sqrt hb.le, inv_mul_cancel₀ hb.ne']
  let v := (a : ℂ) • w
  have hv : star v ⬝ᵥ v = 1 := by
    simp only [v, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, ← mul_assoc, ← hbre, ← Complex.ofReal_mul, ← pow_two, ha,
      Complex.ofReal_one]
  have he : vecMulVec v (star v) = ((a ^ 2 : ℝ) : ℂ) • vecMulVec w (star w) := by
    simp only [v, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_vecMulVec,
      Matrix.vecMulVec_smul, smul_smul, Complex.ofReal_pow, ← pow_two]
  refine ⟨a ^ 2, sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hb)), ?_⟩
  simpa only [he] using unit_outer_complement v hv

omit [Fintype H] [DecidableEq H] in
/-- Subtract the largest allowable positive multiple in direction u. -/
theorem extract_rank_one {Z : Matrix N N ℂ} (hZ : Z.PosSemidef)
    {u : N → ℂ} (hu : u ≠ 0) (hRange : ∃ v, Z *ᵥ v = u) :
    ∃ r : ℝ, 0 < r ∧ (Z * Z - (r : ℂ) • vecMulVec u (star u)).PosSemidef ∧
      (Z * Z - (r : ℂ) • vecMulVec u (star u)).rank < (Z * Z).rank := by
  classical
  obtain ⟨pre, hpre⟩ := hRange
  obtain ⟨J, T, hJ, hT, hZrep⟩ := positive_support_decomposition hZ
  let Jdim := {i // 0 < hZ.isHermitian.eigenvalues i}
  let V : Matrix N Jdim ℂ := J * T
  let w : Jdim → ℂ := Jᴴ *ᵥ pre
  have hu' : V *ᵥ w = u := by
    simpa only [hZrep, Matrix.mulVec_mulVec, V, w] using hpre
  have hw : w ≠ 0 := by
    intro hw
    exact hu (by simpa only [hw, Matrix.mulVec_zero] using hu'.symm)
  have heZ : Z * Z = J * (T * T) * Jᴴ := by
    exact (congrArg (fun Y : Matrix N N ℂ => Y * Y) hZrep).trans (support_square J hJ T)
  have hV : V * Vᴴ = Z * Z := by
    rw [heZ]
    simp only [V, Matrix.conjTranspose_mul, hT.isHermitian.eq, Matrix.mul_assoc]
  have hT2 : Jᴴ * (Z * Z) * J = T * T := by
    calc
      _ = (Jᴴ * J) * (T * T) * (Jᴴ * J) := by
        nth_rw 1 [heZ]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.one_mul, Matrix.mul_one]
  have hcard : Fintype.card Jdim ≤ (Z * Z).rank := by
    rw [← rank_of_isUnit (T * T) (hT.isUnit.mul hT.isUnit), ← hT2]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  obtain ⟨r, hr, hp, hl⟩ := unit_outer_complement_scaled w hw
  have hout : V * vecMulVec w (star w) * Vᴴ = vecMulVec u (star u) := by
    simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, hu']
  have he : V * (1 - (r : ℂ) • vecMulVec w (star w)) * Vᴴ =
      Z * Z - (r : ℂ) • vecMulVec u (star u) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hV, hout]
  refine ⟨r, hr, ?_, ?_⟩
  · rw [← he]
    simpa only [Matrix.conjTranspose_conjTranspose] using hp.conjTranspose_mul_mul_same Vᴴ
  · rw [← he]
    exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans_lt (hl.trans_le hcard)

end Papers.LowTotalDegree.RevisedTensor
