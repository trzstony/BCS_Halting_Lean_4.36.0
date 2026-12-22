module

public import Papers.LowTotalDegree.RevisedTensor.RepeatedCheckScalar
import Mathlib.Tactic

/-! Realize probability-weighted checks as a finite list of matrices. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N Q A I : Type*} [Fintype N]

/-- One layer of the list, including the square-root probability. -/
noncomputable def weightedCheckedList (p : Q → ℝ) (L : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) (j : Q × (A × I)) : Matrix N N ℂ :=
  (√(p j.1) : ℂ) • (L j.1 j.2.1 * W j.2.2 * (L j.1 j.2.1)ᴴ)

omit [Fintype N] in
theorem check_smul_adjoint (c : ℝ) (W : Matrix N N ℂ) :
    ((c : ℂ) • W)ᴴ = (c : ℂ) • Wᴴ := by
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

theorem check_smul_left_gram (t : ℝ) (ht : 0 ≤ t) (W : Matrix N N ℂ) :
    ((√t : ℂ) • W) * ((√t : ℂ) • W)ᴴ = (t : ℂ) • (W * Wᴴ) := by
  rw [check_smul_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht]

theorem check_smul_right_gram (t : ℝ) (ht : 0 ≤ t) (W : Matrix N N ℂ) :
    ((√t : ℂ) • W)ᴴ * ((√t : ℂ) • W) = (t : ℂ) • (Wᴴ * W) := by
  rw [check_smul_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht]

theorem check_smul_mass (t : ℝ) (ht : 0 ≤ t) (W : Matrix N N ℂ) :
    rectSquare ((√t : ℂ) • W) = t * rectSquare W := by
  simp only [rectSquare, check_smul_right_gram t ht, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem check_smul_probe (t : ℝ) (ht : 0 ≤ t) (W : Matrix N N ℂ) (v w : N → ℂ) :
    Complex.normSq (star v ⬝ᵥ (((√t : ℂ) • W) *ᵥ w)) =
      t * Complex.normSq (star v ⬝ᵥ (W *ᵥ w)) := by
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt ht]

theorem check_smul_defect [Fintype Q] [Fintype A]
    (p : Q → ℝ) (M : Q → A → Matrix N N ℂ) (t : ℝ) (ht : 0 ≤ t) (W : Matrix N N ℂ) :
    blockDefect p M ((√t : ℂ) • W) = t * blockDefect p M W := by
  have e (x : Q) (a : A) :
      ((√t : ℂ) • W)ᴴ * M x a * ((√t : ℂ) • W) * M x a =
        (t : ℂ) • (Wᴴ * M x a * W * M x a) := by
    simp only [check_smul_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  change rectSquare ((√t : ℂ) • W) - _ = t * (rectSquare W - _)
  rw [check_smul_mass t ht, mul_sub]
  simp only [e, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

variable [Fintype Q] [Fintype A] [Fintype I]

theorem weightedCheckedList_mass (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ) :
    (∑ j, rectSquare (weightedCheckedList p L W j)) =
      ∑ x, p x * ∑ a, ∑ i, rectSquare (L x a * W i * (L x a)ᴴ) := by
  simp only [Fintype.sum_prod_type, weightedCheckedList, check_smul_mass _ (hp _), mul_sum]

theorem weightedCheckedList_defect (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (M L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ) :
    (∑ j, blockDefect p M (weightedCheckedList p L W j)) =
      arrayDefect p M (fun x (j : A × I) => L x j.1 * W j.2 * (L x j.1)ᴴ) := by
  simp only [Fintype.sum_prod_type, weightedCheckedList, check_smul_defect p M _ (hp _),
    arrayDefect, mul_sum]

omit [Fintype Q] [Fintype A] [Fintype I] in
theorem weightedCheckedList_reflection (swap : I → I)
    (p : Q → ℝ) (L : Q → A → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hW : ∀ i, W (swap i) = (W i)ᴴ) (x : Q) (a : A) (i : I) :
    weightedCheckedList p L W (x, a, swap i) = (weightedCheckedList p L W (x, a, i))ᴴ := by
  simp only [weightedCheckedList, hW, check_smul_adjoint, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]


omit [Fintype N] in
theorem average_state_cap (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (X : Matrix N N ℂ) (F : Q → Matrix N N ℂ) (hF : ∀ x, (X - F x).PosSemidef) :
    (X - ∑ x, (p x : ℂ) • F x).PosSemidef := by
  have h := Matrix.posSemidef_sum univ fun x _ =>
    (hF x).smul (a := (p x : ℂ)) (by exact_mod_cast hp x)
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum, hp1,
    Complex.ofReal_one, one_smul] at h
  exact h

theorem weighted_stateCheck_left [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hK1 : ∀ x, ∑ a, K x a * K x a = 1) {X : Matrix N N ℂ} (hX : X.PosDef)
    (W : I → Matrix N N ℂ) (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    let U := weightedCheckedList p (fun x => stateCheckFactor (K x) X) W
    (X * X - ∑ j, U j * (U j)ᴴ).PosSemidef := by
  simpa only [Fintype.sum_prod_type, weightedCheckedList, check_smul_left_gram _ (hp _),
    Finset.smul_sum] using
      average_state_cap p hp hp1 (X * X) _
        (fun x => stateCheck_left_marginal (K x) (hK x) (hK1 x) hX W hl)

theorem weighted_stateCheck_right [DecidableEq N]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hK1 : ∀ x, ∑ a, K x a * K x a = 1) {X : Matrix N N ℂ} (hX : X.PosDef)
    (W : I → Matrix N N ℂ) (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    let U := weightedCheckedList p (fun x => stateCheckFactor (K x) X) W
    (X * X - ∑ j, (U j)ᴴ * U j).PosSemidef := by
  simpa only [Fintype.sum_prod_type, weightedCheckedList, check_smul_right_gram _ (hp _),
    Finset.smul_sum] using
      average_state_cap p hp hp1 (X * X) _
        (fun x => stateCheck_right_marginal (K x) (hK x) (hK1 x) hX W hr)

theorem weighted_stateCheck_probe [DecidableEq N] [Nonempty A]
    (p : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).PosSemidef) (hM1 : ∀ x, ∑ a, M x a = 1)
    {X : Matrix N N ℂ} (hX : X.PosDef)
    (hnp : ∀ (u : N → ℂ), realForm (1 : Matrix N N ℂ) u u = 1 →
      ∀ f : Q → A, (∑ x, p x * realForm (M x (f x)) u u) ≤ 3 / 4)
    (W : I → Matrix N N ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hW : ListProbeBound (X * X) W b) :
    ListProbeBound (X * X) (weightedCheckedList p
      (fun x => stateCheckFactor (fun a => CFC.sqrt (M x a)) X) W) (3 / 4 * b) := by
  intro v w
  simpa only [Fintype.sum_prod_type, weightedCheckedList, check_smul_probe _ (hp _),
    mul_sum] using stateCheck_probe_contraction p hp M hM hM1 hX
      (homogeneous_no_prediction p M hnp) W hb hW v w

end Papers.LowTotalDegree.RevisedTensor
