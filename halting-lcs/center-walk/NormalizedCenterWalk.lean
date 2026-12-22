import AdditiveRootAverage
import Papers.LowTotalDegree.BCSHalting.CenterWalkCompression
import Papers.LowTotalDegree.BCSHalting.WeightedInvariantAlgebra
import Mathlib.Tactic

set_option autoImplicit false

namespace HaltingLCS.CenterWalk

open Papers.LowTotalDegree.BCSHalting
open CenterSignRounding CenterMarkovWalk CenterMarkovNormalized CenterWalkEnergy
open Matrix Finset Filter
open scoped BigOperators Matrix.Norms.Frobenius Topology

noncomputable section

variable {J n S : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype S] [Nonempty S]
variable (A : Atoms J n) (U : S → unitary (Matrix n n ℂ))

theorem mass_positive (hn : ∀ j, A.p j ≠ 0) (j : J) : 0 < μ A j := by
  apply div_pos _ (by positivity)
  exact lt_of_le_of_ne (weight_nonneg A j) (fun h => hn j (weight_zero_p A j h.symm))

omit [Nonempty S] in
theorem lazy_w_self (j : J) : μ A j / 2 ≤ w A U j j := by
  unfold μ w WeightedMarkovLazy.lazyWeight
  simp only [ite_true]
  have hh := div_le_div_of_nonneg_right
    (show weight A j / 2 ≤ (reversibleWeight A U j j + weight A j) / 2 by
      linarith only [reversible_nonneg A U j j]) (show (0 : ℝ) ≤ Fintype.card n by positivity)
  simpa only [div_right_comm (weight A j) (2 : ℝ) (Fintype.card n : ℝ)] using hh

omit [Nonempty n] in
theorem roots_are_involutions {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (T : V →+ Additive (unitary (Matrix n n ℂ))) (a : V) :
    star (T a).toMul = (T a).toMul := by
  rw [Unitary.star_eq_inv]
  have h : a + a = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hh := congrArg (fun x => (T x).toMul) h
  rw [map_add, map_zero] at hh
  exact inv_eq_of_mul_eq_one_right hh

/-- The exact finite projection of lazy conjugation on real center
coefficients. The explicit nonsymmetrized form is valid for the tested
involutions, without any pointwise normalization of the center by U. -/
theorem projected_lazy (hU : ∀ s, star (U s) = U s) (f : J → ℝ) :
    form A (CenterWalkSmoothing.walk A U f) =
      center A ((1 / 2 : ℝ) • form A f +
        (2 * (Fintype.card S : ℝ))⁻¹ •
          ∑ s, ALTMatrixSmoothing.conjMap (U s) (form A f)) := by
  rw [CenterWalkCompression.walk_compression, ALTMatrixSmoothing.transition_apply]
  congr 1
  simp only [hU, ← two_smul ℝ, ← Finset.smul_sum, smul_smul]
  congr 1
  have hc : (Fintype.card S : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hc]; ring

omit [Nonempty S] in
theorem dirichlet_real (f : J → ℝ) :
    WeightedInvariant.dirichletSq (w A U) (fun j => (f j : ℂ)) =
      (𝔼 s, rootEnergy (U s) (form A f)) / 4 := by
  rw [show WeightedInvariant.dirichletSq (w A U) (fun j => (f j : ℂ)) =
    WeightedCoareaEnergy.energy (w A U) f by
      simp only [WeightedInvariant.dirichletSq, WeightedCoareaEnergy.energy, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]]
  rw [energy_lazy]
  simp only [rootEnergy, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card n : ℝ)),
    ← Finset.expect_div, div_div]
  ring

/-- Lift the verified real-energy formula to complex coefficient vectors. -/
def formComplex (f : J → ℂ) : Matrix n n ℂ :=
  form A (fun j => (f j).re) + Complex.I • form A (fun j => (f j).im)

omit [Nonempty n] in
theorem hermitian_complex_norm (X Y : Matrix n n ℂ) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ‖X + Complex.I • Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  simp only [PolarCornerError.norm_sq_gram, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hx.eq, hy.eq, Matrix.add_mul,
    Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, neg_mul, smul_eq_mul]
  rw [Matrix.trace_mul_comm X Y]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im]
  ring_nf
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

omit [Nonempty n] in
theorem rootEnergy_complex (T : unitary (Matrix n n ℂ)) (f : J → ℂ) :
    rootEnergy T (formComplex A f) =
      rootEnergy T (form A (fun j => (f j).re)) + rootEnergy T (form A (fun j => (f j).im)) := by
  unfold rootEnergy
  rw [commutator_conjugate_norm, commutator_conjugate_norm, commutator_conjugate_norm]
  let X := form A (fun j => (f j).re)
  let Y := form A (fun j => (f j).im)
  let F := ALTMatrixSmoothing.conjMap T
  have hX : (F X - X).IsHermitian := by
    apply Matrix.IsHermitian.sub _ (form_hermitian A _)
    rw [ALTMatrixSmoothing.conjMap_apply]
    change (((T : Matrix n n ℂ) * X * (T : Matrix n n ℂ)ᴴ)ᴴ) = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (form_hermitian A (fun j => (f j).re)).eq, X, Matrix.mul_assoc]
  have hY : (F Y - Y).IsHermitian := by
    apply Matrix.IsHermitian.sub _ (form_hermitian A _)
    rw [ALTMatrixSmoothing.conjMap_apply]
    change (((T : Matrix n n ℂ) * Y * (T : Matrix n n ℂ)ᴴ)ᴴ) = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (form_hermitian A (fun j => (f j).im)).eq, Y, Matrix.mul_assoc]
  change (‖F (X + Complex.I • Y) - (X + Complex.I • Y)‖ / _) ^ 2 = _
  rw [map_add, map_smul, show F X + Complex.I • F Y - (X + Complex.I • Y) =
    (F X - X) + Complex.I • (F Y - Y) by rw [smul_sub]; abel]
  simp only [div_pow, hermitian_complex_norm _ _ hX hY]
  exact add_div _ _ _

omit [Nonempty S] in
theorem dirichlet_complex (f : J → ℂ) :
    WeightedInvariant.dirichletSq (w A U) f = (𝔼 s, rootEnergy (U s) (formComplex A f)) / 4 := by
  let fr := fun i : J => ((f i).re : ℂ)
  let fi := fun i : J => ((f i).im : ℂ)
  have hs : WeightedInvariant.dirichletSq (w A U) f =
      WeightedInvariant.dirichletSq (w A U) fr + WeightedInvariant.dirichletSq (w A U) fi := by
    simp only [WeightedInvariant.dirichletSq, ← add_div, ← Finset.sum_add_distrib, ← mul_add]
    apply congrArg (fun x : ℝ => x / 2)
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simp only [fr, fi, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hs, dirichlet_real, dirichlet_real]
  simp only [rootEnergy_complex, Finset.expect_add_distrib, add_div]

variable {J₀ : ℕ → Type} [∀ i, Fintype (J₀ i)] [∀ i, DecidableEq (J₀ i)]
  {dim : ℕ → ℕ} [∀ i, Nonempty (Fin (dim i))]
  {S₀ : ℕ → Type} [∀ i, Fintype (S₀ i)] [∀ i, Nonempty (S₀ i)]
  (B : ∀ i, Atoms (J₀ i) (Fin (dim i)))
  (U₀ : ∀ i, S₀ i → unitary (Matrix (Fin (dim i)) (Fin (dim i)) ℂ))

theorem walkReversible :
    WeightedInvariant.Reversible (fun i => μ (B i)) (fun i => w (B i) (U₀ i)) where
  mass_nonneg i j := div_nonneg (weight_nonneg _ _) (by positivity)
  edge_nonneg i := w_nonneg (B i) (U₀ i)
  symmetric i := w_symm (B i) (U₀ i)
  row_sum i := w_rows (B i) (U₀ i)

end

end HaltingLCS.CenterWalk
