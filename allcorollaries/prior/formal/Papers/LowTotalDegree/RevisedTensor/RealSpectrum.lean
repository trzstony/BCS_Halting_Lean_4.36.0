module

public import Papers.LowTotalDegree.RevisedTensor.DiagonalChange
public import Papers.LowTotalDegree.RevisedTensor.FourCopy
import Mathlib.Tactic

/-! Real spectral coordinates for the auxiliary test in (M9) and the four-copy step. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- The test in normalized covariance coordinates remains positive definite. -/
theorem normalized_test_pd {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef) :
    ((CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹).PosDef := by
  let G := CFC.sqrt P
  have hG : G * G = P := by simpa only [G, pow_two] using CFC.sq_sqrt P
  have hdet : IsUnit G.det := by
    have h := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    rw [← hG, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hU := (Matrix.isUnit_iff_isUnit_det G⁻¹).mpr (G.isUnit_nonsing_inv_det hdet)
  have hHerm : (G⁻¹).IsHermitian := (CFC.sqrt_nonneg P).posSemidef.inv.isHermitian
  have h := hT.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)
  simpa only [hHerm.eq] using h

omit [Fintype I] [DecidableEq I] in
/-- Strict positivity on complex vectors in particular gives strict positivity
on the real vectors used for the real spectral theorem. -/
theorem real_posDef_of_complex [Finite I] {D : Matrix I I ℝ}
    (hD : (D.map Complex.ofReal).PosDef) : D.PosDef := by
  classical
  let _ := Fintype.ofFinite I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · change Dᴴ = D
    ext i j
    exact Complex.ofReal_injective (by
      simpa using congrArg (fun M : Matrix I I ℂ => M i j) hD.isHermitian.eq)
  · let z : I → ℂ := fun i => (v i : ℂ)
    have hz : z ≠ 0 := by
      intro h
      apply hv
      funext i
      exact Complex.ofReal_injective (congrFun h i)
    have hp := (Complex.pos_iff.mp (hD.dotProduct_mulVec_pos hz)).1
    simpa [z, dotProduct, Matrix.mulVec, Complex.re_sum, ← Complex.ofReal_mul] using hp

/-- A real positive test has a diagonalizing unitary with real entries even when
its eventual use is on complex tensors of matrices. -/
theorem real_spectral_coordinates (D : Matrix I I ℝ) (hD : D.PosDef) :
    ∃ (U : Matrix I I ℂ) (d : I → ℝ),
      (∀ i j, (U i j).im = 0) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i, 0 < d i) ∧ Uᴴ * D.map Complex.ofReal * U = diagonal (fun i => (d i : ℂ)) := by
  let V := hD.isHermitian.eigenvectorUnitary
  let U := (V : Matrix I I ℝ).map Complex.ofReal
  let d := hD.isHermitian.eigenvalues
  have hmap (M N : Matrix I I ℝ) :
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
    exact Matrix.map_mul (f := Complex.ofRealHom)
  have hstar : (V : Matrix I I ℝ)ᴴ.map Complex.ofReal = Uᴴ := by
    ext i j
    simp [U]
  have hone : (1 : Matrix I I ℝ).map Complex.ofReal = 1 := by
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have hdiag : (diagonal d).map Complex.ofReal = diagonal (fun i => (d i : ℂ)) := by
    exact Matrix.diagonal_map Complex.ofReal_zero
  have hleft : (V : Matrix I I ℝ)ᴴ * (V : Matrix I I ℝ) = 1 := Unitary.coe_star_mul_self V
  have hright : (V : Matrix I I ℝ) * (V : Matrix I I ℝ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hd : (V : Matrix I I ℝ)ᴴ * D * (V : Matrix I I ℝ) = diagonal d := by
    have hh := hD.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using hh
  refine ⟨U, d, fun _ _ => Complex.ofReal_im _, ?_, ?_, hD.eigenvalues_pos, ?_⟩
  · simpa only [hmap, hstar, hone] using congrArg (fun M => M.map Complex.ofReal) hleft
  · simpa only [hmap, hstar, hone] using congrArg (fun M => M.map Complex.ofReal) hright
  · simpa only [hmap, hstar, hdiag] using congrArg (fun M => M.map Complex.ofReal) hd

/-- In the spectral basis on both tensor positions the normalized test has exactly
the scalar denominator from (M9). -/
theorem spectral_payoff_change
    {D U : Matrix I I ℂ} (hD : D.PosDef) (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1)
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (hspec : Uᴴ * D * U = diagonal fun i => (d i : ℂ))
    (t : I × (I × O) → ℂ) :
    (⨆ z, quadraticPayoff (1 + jointIndex D D⁻¹) t z) =
      ⨆ z, quadraticPayoff
        (diagonal fun i : I × (I × O) => ((1 + d i.1 / d i.2.1 : ℝ) : ℂ))
        ((jointIndex U U)ᴴ *ᵥ t) z := by
  let C := jointIndex (O := O) U U
  let H := 1 + jointIndex (O := O) D D⁻¹
  have hdi := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hi : Uᴴ * D⁻¹ * U = (diagonal fun i => (d i : ℂ))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hspec]
    calc
      _ = Uᴴ * D * (U * Uᴴ) * D⁻¹ * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hr, mul_one, Matrix.mul_assoc Uᴴ D, Matrix.mul_nonsing_inv _ hdi, mul_one, hl]
  have hcoeff : Cᴴ * H * C =
      diagonal fun i : I × (I × O) => ((1 + d i.1 / d i.2.1 : ℝ) : ℂ) := by
    rw [← normalized_diagonal_coeff d hd]
    simp only [C, H, jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
      hl, hspec, hi, Matrix.one_kronecker_one]
  have hunit : C * Cᴴ = 1 := by
    simp only [C, jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hr, Matrix.mul_one, Matrix.one_kronecker_one]
  have hsurj : Function.Surjective (fun z => C *ᵥ z) := by
    intro v
    refine ⟨Cᴴ *ᵥ v, ?_⟩
    change C *ᵥ (Cᴴ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  rw [← payoff_sup_congr_eq C H t hsurj, hcoeff]

omit [DecidableEq I] in
/-- Spectral coordinates rotate the Hermitian columns by real coefficients,
so the rotated list is still Hermitian. -/
noncomputable def rotateList {N : Type*} (U : Matrix I I ℂ) (W : I → Matrix N N ℂ)
    (i : I) : Matrix N N ℂ :=
  ∑ j, U j i • W j

omit [DecidableEq I] in
theorem rotateList_hermitian {N : Type*} (U : Matrix I I ℂ)
    (hU : ∀ i j, (U i j).im = 0) (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) (i : I) : (rotateList U W i).IsHermitian := by
  change (rotateList U W i)ᴴ = rotateList U W i
  unfold rotateList
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (hW _).eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Complex.ext <;> simp [hU]

omit [Fintype I] [DecidableEq I] in
/-- Reflection of a matrix-product pair yields the required squared-amplitude
symmetry after summing over the matrix-output entries. -/
theorem pair_product_reflected_amplitudes {N : Type*} [Fintype N] (W : I → Matrix N N ℂ)
    (hW : ∀ i, (W i).IsHermitian) (K : Matrix N N ℂ) (hK : K.IsHermitian) (i j : I) :
    (∑ k : N × N, Complex.normSq (pairProduct W K i j k.1 k.2)) =
      ∑ k : N × N, Complex.normSq (pairProduct W K j i k.1 k.2) := by
  rw [← pairProduct_adjoint W K hW hK i j]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.normSq_conj]
  exact Finset.sum_comm

omit [DecidableEq I] in
/-- Independent real factors act separately on the two lists of a matrix-product tensor. -/
theorem rotate_pair_mixed {N : Type*} [Fintype N] [DecidableEq N]
    (U V : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0) (hV : ∀ i j, (V i j).im = 0)
    (W Z : I → Matrix N N ℂ) (K : Matrix N N ℂ) :
    (jointIndex U V)ᴴ *ᵥ (fun p : I × (I × (N × N)) =>
      (W p.1 * K * Z p.2.1) p.2.2.1 p.2.2.2) =
      fun p => (rotateList U W p.1 * K * rotateList V Z p.2.1) p.2.2.1 p.2.2.2 := by
  funext p
  obtain ⟨i, j, a, b⟩ := p
  have hstar (r s : I) : star (U r s) = U r s := by
    apply Complex.ext <;> simp [hU]
  have hstarV (r s : I) : star (V r s) = V r s := by
    apply Complex.ext <;> simp [hV]
  rw [jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, hstar, hstarV,
    Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp only [rotateList, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  let g (x y : N) := U s i * V r j * (W s * K * Z r) x y
  have hg (x : N) :
      (∑ y, if a = x then if b = y then g x y else 0 else 0) =
        if a = x then g x b else 0 := by
    split <;> simp_all
  simp only [hg, Finset.sum_ite_eq, Finset.mem_univ, ite_true, g]
  ring

omit [DecidableEq I] in
/-- Applying the real auxiliary basis change to the two tensor indices is the
same as rotating the underlying Hermitian list before taking its pair product. -/
theorem rotate_pair_product {N : Type*} [Fintype N] [DecidableEq N]
    (U : Matrix I I ℂ) (hU : ∀ i j, (U i j).im = 0)
    (W : I → Matrix N N ℂ) (K : Matrix N N ℂ) :
    (jointIndex U U)ᴴ *ᵥ (fun p : I × (I × (N × N)) =>
      pairProduct W K p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p => pairProduct (rotateList U W) K p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  rotate_pair_mixed U U hU hU W W K

/-- M9 for a general real normalized test. The equality identifying the normalized
tensor with the pair products is supplied by the covariance-column construction. -/
theorem weightedScore_self_real_pair {N : Type*} [Fintype N] [DecidableEq N]
    (μ : I × (I × (N × N)) → ℂ) {P T : Matrix I I ℂ} (hP : P.PosDef) (hT : T.PosDef)
    (D : Matrix I I ℝ)
    (hreal : (CFC.sqrt P)⁻¹ * T * (CFC.sqrt P)⁻¹ = D.map Complex.ofReal)
    (W : I → Matrix N N ℂ) (hW : ∀ i, (W i).IsHermitian)
    (K : Matrix N N ℂ) (hK : K.IsHermitian)
    (ht : jointIndex (CFC.sqrt P) (CFC.sqrt P) *ᵥ μ =
      fun p => pairProduct W K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    weightedScore μ P T P T =
      (∑ p : I × (I × (N × N)),
        Complex.normSq (pairProduct W K p.1 p.2.1 p.2.2.1 p.2.2.2)) / 2 := by
  have hD : (D.map Complex.ofReal).PosDef := hreal ▸ normalized_test_pd hP hT
  obtain ⟨U, d, hU, hl, hr, hd, hspec⟩ :=
    real_spectral_coordinates D (real_posDef_of_complex hD)
  let t : I × (I × (N × N)) → ℂ := fun p =>
    pairProduct W K p.1 p.2.1 p.2.2.1 p.2.2.2
  let C : Matrix (I × (I × (N × N))) (I × (I × (N × N))) ℂ := jointIndex U U
  have hCC : C * Cᴴ = 1 := by
    simp only [C, jointIndex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hr, Matrix.mul_one, Matrix.one_kronecker_one]
  have hrot : Cᴴ *ᵥ t = fun p =>
      pairProduct (rotateList U W) K p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    rotate_pair_product U hU W K
  have href (i j : I) :
      (∑ k, Complex.normSq ((Cᴴ *ᵥ t) (i, j, k))) =
        ∑ k, Complex.normSq ((Cᴴ *ᵥ t) (j, i, k)) := by
    rw [hrot]
    exact pair_product_reflected_amplitudes _ (rotateList_hermitian U hU W hW) K hK i j
  have hnorm : (∑ p, Complex.normSq ((Cᴴ *ᵥ t) p)) = ∑ p, Complex.normSq (t p) := by
    have he : star (Cᴴ *ᵥ t) ⬝ᵥ (Cᴴ *ᵥ t) = star t ⬝ᵥ t := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hCC, Matrix.one_mulVec]
    have hh := congrArg Complex.re he
    simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using hh
  rw [weightedScore_self_change μ hP, hreal, ht, spectral_payoff_change hD hl hr d hd hspec,
    diagonal_pair_payoff d hd _ href, hnorm]

end Papers.LowTotalDegree.RevisedTensor
