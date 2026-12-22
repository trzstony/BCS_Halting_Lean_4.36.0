module

public import Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
public import Papers.LowTotalDegree.BCSHalting.ComparisonFourierEffects
import Mathlib.Tactic

/-! The Fourier Cauchy–Schwarz estimate in main.tex, Corollary "Three-player XOR
games". The three-party state is the original density matrix; the state need
not be pure, and the sign observables may be arbitrary Hermitian contractions. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFourier

open Matrix QuantumParallelRepetition ComparisonOperatorCauchy Cslib.Quantum
open scoped ComplexOrder MatrixOrder Kronecker

variable {E A B n m k : Type}
  [Fintype E] [Fintype A] [Fintype B] [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq A] [DecidableEq B] [DecidableEq n] [DecidableEq m] [DecidableEq k]

/-- Cardinality of the subset represented by a Walsh index. -/
def level (s : A → Bool) : ℕ := (Finset.univ.filter fun a => s a = true).card

/-- The noise factor restricted to odd levels. -/
noncomputable def noiseFactor (r : ℝ) (s : A → Bool) : ℝ :=
  if Odd (level s) then r ^ level s else 0

/-- The parity of each projection fiber defines the correlated Walsh index. -/
def oddImage (π : A → B) (s : A → Bool) : B → Bool :=
  fun b => decide (Odd (Finset.univ.filter fun a => s a = true ∧ π a = b).card)

private theorem expect_smul_real {d : Type} [Fintype d] (ρ : DensityMatrix d)
    (a : ℝ) (M : Matrix d d ℂ) : expect ρ (a • M) = a * expect ρ M := by
  simp only [expect, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.re_ofReal_mul _ _

private theorem expect_nonneg {d : Type} [Fintype d]
    (ρ : DensityMatrix d) {M : Matrix d d ℂ} (hM : 0 ≤ M) : 0 ≤ expect ρ M := by
  classical
  exact trace_mul_posSemidef_nonneg ρ.positive (Matrix.nonneg_iff_posSemidef.mp hM)

private theorem expect_mono {d : Type} [Fintype d]
    (ρ : DensityMatrix d) {M N : Matrix d d ℂ} (h : M ≤ N) :
    expect ρ M ≤ expect ρ N := by
  have h' := expect_nonneg ρ (sub_nonneg.mpr h)
  simpa only [expect, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using h'

private theorem expect_sum {d I : Type} [Fintype d] [Fintype I]
    (ρ : DensityMatrix d) (F : I → Matrix d d ℂ) :
    expect ρ (∑ i, F i) = ∑ i, expect ρ (F i) := by
  simp only [expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem expect_one {d : Type} [Fintype d] [DecidableEq d] (ρ : DensityMatrix d) :
    expect ρ 1 = 1 := by simp [expect, ρ.trace_one]

set_option maxHeartbeats 800000 in
-- Matrix order inference for the product register and tensor-lifted Parseval bound.
open Classical in
private theorem third_energy_le_one
    (ρ : DensityMatrix ((n × m) × k)) (W : (A → Bool) → Matrix k k ℂ)
    (hW : ∀ f, star (W f) * W f ≤ 1) :
    ∑ s, expect ρ ((1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ
      (star (fourierCoeff W s) * fourierCoeff W s)) ≤ 1 := by
  let F := fun s => star (fourierCoeff W s) * fourierCoeff W s
  have hF0 : 0 ≤ ∑ s, F s := Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  have hF1 : ∑ s, F s ≤ 1 := sum_fourierEffects_le_one W hW
  have hplus : ((1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ (∑ s, F s)) ≤ 1 := by
    have hmono := TraceCharacter.kronecker_mono_effect
      (A := (1 : Matrix (n × m) (n × m) ℂ)) zero_le_one hF0 le_rfl hF1
    simpa only [Matrix.one_kronecker_one] using hmono
  have hsplit : ((1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ (∑ s, F s)) =
      ∑ s, (1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ F s := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]
  simpa only [hsplit, expect_sum, expect_one, F] using expect_mono ρ hplus

variable (ρ : DensityMatrix ((n × m) × k))
  (p : E → ℝ) (π : E → A → B)
  (U : E → (A → Bool) → Matrix n n ℂ) (V : E → (B → Bool) → Matrix m m ℂ)
  (W : E → (A → Bool) → Matrix k k ℂ) (r : ℝ)

/-- The unnormalized Fourier expression for the three-player bias. The
edge-sampling weights are supplied separately from the string noise. -/
noncomputable def fourierBias : ℝ :=
  ∑ e, p e * ∑ s, noiseFactor r s * expect ρ
    ((fourierCoeff (U e) s ⊗ₖ fourierCoeff (V e) (oddImage (π e) s)) ⊗ₖ
       fourierCoeff (W e) s)

/-- The manuscript's p_S: original-state expectation of the two local
squared coefficients, with the identity on the third register. -/
noncomputable def squareMass (e : E) (s : A → Bool) : ℝ :=
  expect ρ (((star (fourierCoeff (U e) s) * fourierCoeff (U e) s) ⊗ₖ
    (star (fourierCoeff (V e) (oddImage (π e) s)) *
      fourierCoeff (V e) (oddImage (π e) s))) ⊗ₖ (1 : Matrix k k ℂ))

open Classical in
/-- The manuscript's exact squared-bias estimate, with no loss in the Cauchy–Schwarz
step. The adjoint times the coefficient equals its square for Hermitian input. -/
theorem fourierBias_sq_le
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hWherm : ∀ e f, IsSelfAdjoint (W e f))
    (hW : ∀ e f, star (W e f) * W e f ≤ 1) :
    |fourierBias ρ p π U V W r| ^ 2 ≤
      ∑ e, p e * ∑ s, (noiseFactor r s)^2 * squareMass ρ π U V e s := by
  let L : E → (A → Bool) → Matrix ((n × m) × k) ((n × m) × k) ℂ :=
    fun e s => noiseFactor r s •
      ((fourierCoeff (U e) s ⊗ₖ fourierCoeff (V e) (oddImage (π e) s)) ⊗ₖ (1 : Matrix k k ℂ))
  let R : E → (A → Bool) → Matrix ((n × m) × k) ((n × m) × k) ℂ :=
    fun e s => (1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ fourierCoeff (W e) s
  have hRherm (e : E) (s : A → Bool) :
      (fourierCoeff (W e) s)ᴴ = fourierCoeff (W e) s :=
    (isSelfAdjoint_fourierCoeff (hWherm e) s).star_eq
  have hRL (e : E) (s : A → Bool) : expect ρ ((R e s)ᴴ * L e s) =
      noiseFactor r s * expect ρ
        ((fourierCoeff (U e) s ⊗ₖ fourierCoeff (V e) (oddImage (π e) s)) ⊗ₖ
          fourierCoeff (W e) s) := by
    simp only [R, L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hRherm,
      Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      expect_smul_real]
  have hRR (e : E) (s : A → Bool) : expect ρ ((R e s)ᴴ * R e s) =
      expect ρ ((1 : Matrix (n × m) (n × m) ℂ) ⊗ₖ
        (star (fourierCoeff (W e) s) * fourierCoeff (W e) s)) := by
    simp only [R, star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hLL (e : E) (s : A → Bool) : expect ρ ((L e s)ᴴ * L e s) =
      (noiseFactor r s)^2 * squareMass ρ π U V e s := by
    simp only [L, squareMass, star_eq_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, expect_smul_real, pow_two]
  have henergy :
      (∑ e, p e * ∑ s, expect ρ ((R e s)ᴴ * R e s)) ≤ 1 := by
    simp only [hRR]
    calc
      _ ≤ ∑ e, p e * 1 := Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (third_energy_le_one ρ (W e) (hW e)) (hp e)
      _ = 1 := by simpa only [mul_one] using hp1
  have hmass : 0 ≤ ∑ e, p e * ∑ s, (noiseFactor r s)^2 * squareMass ρ π U V e s := by
    simp only [← hLL]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hp e) <|
      Finset.sum_nonneg fun s _ => expect_nonneg ρ (star_mul_self_nonneg (L e s))
  have hc := abs_weighted_pair_le ρ p hp R L
  simp only [hRL, hLL] at hc
  have hh := hc.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) <|
    (Real.sqrt_le_sqrt henergy).trans_eq Real.sqrt_one)
  simpa only [Real.sq_sqrt hmass, fourierBias] using pow_le_pow_left₀ (abs_nonneg _) hh 2


#print axioms fourierBias_sq_le

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFourier
