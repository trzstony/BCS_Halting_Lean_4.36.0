module

public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORFourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic

/-! The handwritten three-player XOR sampler: exact Walsh expansion of the unnormalized test. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSampler

open Matrix QuantumParallelRepetition ComparisonOperatorCauchy Cslib.Quantum ThreePlayerXORFourier
open scoped ComplexOrder MatrixOrder Kronecker

variable {A B n m k : Type}
  [Fintype A] [Fintype B] [Fintype n] [Fintype m] [Fintype k]
  [DecidableEq A] [DecidableEq B]

private theorem expect_smul_real {d : Type} [Fintype d] (ρ : DensityMatrix d)
    (a : ℝ) (M : Matrix d d ℂ) : expect ρ (a • M) = a * expect ρ M := by
  simp only [expect, Matrix.mul_smul, Matrix.trace_smul]
  exact Complex.re_ofReal_mul _ _

private theorem expect_sum {d I : Type} [Fintype d] [Fintype I]
    (ρ : DensityMatrix d) (F : I → Matrix d d ℂ) :
    expect ρ (∑ i, F i) = ∑ i, expect ρ (F i) := by
  simp only [expect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

section Walsh
open Cslib Cslib.BitString
open Finset hiding expect

/-- A character of the sign cube; the true input bits represent the minus sign. -/
noncomputable def walshSign (s a : A → Bool) : ℝ := signVal (s ⬝ᵥ a)

omit [DecidableEq A] in
private theorem dotProduct_parity (s a : A → Bool) :
    s ⬝ᵥ a = parityOn (univ.filter fun i => s i = true) a := by
  rw [parityOn_eq_sum, dotProduct, sum_filter]
  exact sum_congr rfl fun i _ => by cases s i <;> cases a i <;> rfl

omit [Fintype A] [DecidableEq A] in
private theorem parityOn_const_true (S : Finset A) :
    parityOn S (fun _ => true) = decide (Odd S.card) := by
  simp [parityOn, Nat.odd_iff]

omit [DecidableEq A] in
/-- The Walsh index of the pullback of a sign function is the odd-fiber image. -/
theorem walshSign_pullback (π : A → B) (s : A → Bool) (g : B → Bool) :
    walshSign s (fun a => g (π a)) = walshSign (oddImage π s) g := by
  unfold walshSign
  congr 1
  rw [dotProduct_parity, parityOn_eq_sum]
  have hf := sum_fiberwise_eq_sum_filter (univ.filter fun i => s i = true)
    (univ : Finset B) π (fun a => g (π a))
  simp only [mem_univ, filter_true_of_mem (fun _ _ => trivial)] at hf
  rw [← hf]
  unfold dotProduct
  refine sum_congr rfl fun b _ => ?_
  let T := univ.filter fun a => s a = true ∧ π a = b
  have hT : {a ∈ (univ.filter fun i => s i = true) | π a = b} = T := by
    ext a
    simp [T]
  rw [hT]
  have hs : (∑ a ∈ T, g (π a)) = ∑ _a ∈ T, g b := by
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2.2]
  rw [hs]
  have hodd : oddImage π s b = ∑ _a ∈ T, (true : Bool) := by
    rw [← parityOn_eq_sum, parityOn_const_true]
    rfl
  rw [hodd, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  exact (one_mul (g b)).symm

omit [DecidableEq A] in
private theorem walshSign_add (s f g : A → Bool) :
    walshSign s (f + g) = walshSign s f * walshSign s g := by
  rw [walshSign, dotProduct_add, Bool.add_eq_xor, signVal_xor]
  rfl

/-- Flipping every sign kills each even Fourier level of an odd observable. -/
theorem fourierCoeff_even_eq_zero {R : Type*} [Ring R] [Algebra ℂ R]
    (F : (A → Bool) → R) (hF : ∀ f, F (f + fun _ => true) = -F f)
    (s : A → Bool) (hs : ¬ Odd (level s)) : fourierCoeff F s = 0 := by
  have hsign : walshSign s (fun _ => true) = 1 := by
    rw [walshSign, dotProduct_parity s, parityOn_const_true]
    change signVal (decide (Odd (level s))) = 1
    simp only [hs, decide_false, signVal_false]
  have hw : walshSum F s = -walshSum F s := by
    change (∑ a, (walshSign s a : ℂ) • F a) = -(∑ a, (walshSign s a : ℂ) • F a)
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (fun _ : A => true))]
    simp only [Equiv.coe_addRight, hF, smul_neg, walshSign_add, hsign, mul_one,
      sum_neg_distrib]
  have hz : (2 : ℂ) • walshSum F s = 0 := by
    rw [two_smul]
    nth_rw 1 [hw]
    exact neg_add_cancel _
  rw [fourierCoeff, (smul_eq_zero.mp hz).resolve_left (by norm_num), smul_zero]

/-- The inverse Walsh expansion for arbitrary matrix (or algebra) inputs. -/
theorem sum_walshSign_smul_fourierCoeff {R : Type*} [Ring R] [Algebra ℂ R]
    (F : (A → Bool) → R) (f : A → Bool) :
    (∑ s, (walshSign s f : ℂ) • fourierCoeff F s) = F f := by
  classical
  let c : ℂ := (((2 : ℝ) ^ Fintype.card A)⁻¹ : ℝ)
  simp only [fourierCoeff, ← Complex.coe_smul, walshSum, smul_sum, smul_smul, walshSign]
  rw [sum_comm]
  trans ∑ y, (c * ∑ s, ((signVal (s ⬝ᵥ f) * signVal (s ⬝ᵥ y) : ℝ) : ℂ)) • F y
  · refine sum_congr rfl fun y _ => ?_
    rw [mul_sum, sum_smul]
    refine sum_congr rfl fun a _ => ?_
    simp only [Complex.ofReal_mul]
    congr 1
    unfold c
    ring
  simp only [sum_signVal_mul_signVal]
  rw [sum_eq_single f]
  · have hc : c * (2 : ℂ)^Fintype.card A = 1 := by
      unfold c
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        inv_mul_cancel₀ (by positivity)]
    simp only [ite_true, hc, one_smul]
  · intro f' _ h
    simp [Ne.symm h]
  · simp

/-- Probability of an independent biased sign string. -/
noncomputable def noiseWeight (r : ℝ) (z : A → Bool) : ℝ :=
  ∏ a, if z a then (1 - r) / 2 else (1 + r) / 2

/-- A product of independent signs has mean r raised to the size of its support. -/
theorem noiseWeight_walshSign_sum (r : ℝ) (s : A → Bool) :
    ∑ z, noiseWeight r z * walshSign s z = r ^ level s := by
  classical
  simp only [noiseWeight, walshSign, dotProduct, signVal_sum, ← prod_mul_distrib]
  change (∑ z : A → Bool, ∏ a, (if z a then (1-r)/2 else (1+r)/2) *
    signVal (s a * z a)) = _
  have hf := (prod_univ_sum (fun _ : A => (univ : Finset Bool))
    (fun a b => (if b then (1-r)/2 else (1+r)/2) * signVal (s a * b))).symm
  rw [Fintype.piFinset_univ] at hf
  rw [hf]
  have hsingle (a : A) :
      (∑ b : Bool, (if b then (1-r)/2 else (1+r)/2) * signVal (s a * b)) =
      if s a then r else 1 := by
    cases s a <;> rw [Fintype.univ_bool] <;> norm_num [signVal, Bool.mul_eq_and] <;> ring
  simp only [hsingle]
  rw [← prod_filter, prod_const]
  rfl

end Walsh


section Sampler
open Cslib Cslib.BitString
open Finset hiding expect

noncomputable def cubeNorm (ι : Type) [Fintype ι] : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹

/-- The original sampler, before folding and signed-mass normalization. Its
Boolean pointwise addition is the product of the three corresponding signs. -/
noncomputable def rawEdgeBias
    (ρ : DensityMatrix ((n × m) × k)) (π : A → B) (r : ℝ)
    (U : (A → Bool) → Matrix n n ℂ) (V : (B → Bool) → Matrix m m ℂ)
    (W : (A → Bool) → Matrix k k ℂ) : ℝ :=
  cubeNorm A * (cubeNorm B * ∑ f, ∑ g, ∑ z, noiseWeight r z *
    expect ρ ((U f ⊗ₖ V g) ⊗ₖ W (f + (fun a => g (π a)) + z)))

private theorem kronecker_sum_right_real {a b I : Type} [Fintype I]
    (P : Matrix a a ℂ) (Q : I → Matrix b b ℂ) :
    P ⊗ₖ (∑ i, Q i) = ∑ i, P ⊗ₖ Q i := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sum_left_real {a b I : Type} [Fintype I]
    (P : I → Matrix a a ℂ) (Q : Matrix b b ℂ) :
    (∑ i, P i) ⊗ₖ Q = ∑ i, P i ⊗ₖ Q := by
  ext ⟨j, k⟩ ⟨j', k'⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem cubeNorm_sum_smul {a d : Type}
    [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
    (F : (a → Bool) → Matrix d d ℂ) (s : a → Bool) :
    cubeNorm a • ∑ f, walshSign s f • F f = fourierCoeff F s := by
  simp only [cubeNorm, fourierCoeff, walshSum, walshSign, Complex.coe_smul]

open Classical in
private theorem hats_pairing_eq
    (ρ : DensityMatrix ((n × m) × k))
    (U : (A → Bool) → Matrix n n ℂ) (V : (B → Bool) → Matrix m m ℂ)
    (F : Matrix k k ℂ) (s : A → Bool) (t : B → Bool) :
    cubeNorm A * (cubeNorm B * (∑ f, ∑ g,
        walshSign s f * walshSign t g * expect ρ ((U f ⊗ₖ V g) ⊗ₖ F))) =
      expect ρ ((fourierCoeff U s ⊗ₖ fourierCoeff V t) ⊗ₖ F) := by
  rw [← cubeNorm_sum_smul, ← cubeNorm_sum_smul]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, kronecker_sum_left_real,
    kronecker_sum_right_real, expect_smul_real, expect_sum, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  ring

open Classical in
/-- Identifies the coefficient expression with the actual independent-noise
sampler on each projection edge. -/
theorem rawEdgeBias_eq
    (ρ : DensityMatrix ((n × m) × k)) (π : A → B) (r : ℝ)
    (U : (A → Bool) → Matrix n n ℂ) (V : (B → Bool) → Matrix m m ℂ)
    (W : (A → Bool) → Matrix k k ℂ)
    (hWodd : ∀ f, W (f + fun _ => true) = -W f) :
    rawEdgeBias ρ π r U V W = ∑ s, noiseFactor r s * expect ρ
      ((fourierCoeff U s ⊗ₖ fourierCoeff V (oddImage π s)) ⊗ₖ fourierCoeff W s) := by
  let F (f : A → Bool) (g : B → Bool) (s : A → Bool) :=
    expect ρ ((U f ⊗ₖ V g) ⊗ₖ fourierCoeff W s)
  have hsum (f : A → Bool) (g : B → Bool) (z : A → Bool) :
      expect ρ ((U f ⊗ₖ V g) ⊗ₖ W (f + (fun a => g (π a)) + z)) =
        ∑ s, walshSign s f * walshSign (oddImage π s) g * walshSign s z * F f g s := by
    conv_lhs =>
      rw [← sum_walshSign_smul_fourierCoeff W (f + (fun a => g (π a)) + z)]
    simp only [Complex.coe_smul, kronecker_sum_right_real, Matrix.kronecker_smul,
      expect_sum, expect_smul_real, walshSign_add, walshSign_pullback, F]
  have hnoise (f : A → Bool) (g : B → Bool) :
      (∑ z, noiseWeight r z *
        expect ρ ((U f ⊗ₖ V g) ⊗ₖ W (f + (fun a => g (π a)) + z))) =
      ∑ s, r ^ level s * (walshSign s f * walshSign (oddImage π s) g * F f g s) := by
    simp only [hsum, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← noiseWeight_walshSign_sum]
    simp only [Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    ring
  have havg :
      (∑ f, ∑ g, ∑ s, r ^ level s * (walshSign s f * walshSign (oddImage π s) g * F f g s)) =
      ∑ s, r ^ level s * ∑ f, ∑ g, walshSign s f * walshSign (oddImage π s) g * F f g s := by
    conv_lhs =>
      enter [2, f]
      rw [sum_comm]
    rw [sum_comm]
    simp only [Finset.mul_sum]
  simp only [rawEdgeBias, hnoise, havg]
  have hL : cubeNorm A * (cubeNorm B * ∑ s, r ^ level s *
      ∑ f, ∑ g, walshSign s f * walshSign (oddImage π s) g * F f g s) =
      ∑ s, cubeNorm A * (cubeNorm B * (r ^ level s *
        ∑ f, ∑ g, walshSign s f * walshSign (oddImage π s) g * F f g s)) := by
    rw [← mul_sum, ← mul_sum]
  rw [hL]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Odd (level s)
  · simp only [noiseFactor, ite_eq_left hs]
    have h := hats_pairing_eq ρ U V (fourierCoeff W s) s (oddImage π s)
    rw [← h]
    unfold F
    ring
  · simp [noiseFactor, hs, fourierCoeff_even_eq_zero W hWodd s hs, F, expect]

end Sampler


open Classical in
/-- The edge-average of the concrete raw sampler satisfies the verified Fourier
bound. The use of classical choice here does not purify the state. -/
theorem rawBias_sq_le {E : Type} [Fintype E]
    (ρ : DensityMatrix ((n × m) × k)) (p : E → ℝ) (π : E → A → B) (r : ℝ)
    (U : E → (A → Bool) → Matrix n n ℂ) (V : E → (B → Bool) → Matrix m m ℂ)
    (W : E → (A → Bool) → Matrix k k ℂ)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∑ e, p e = 1)
    (hWodd : ∀ e f, W e (f + fun _ => true) = -W e f)
    (hWherm : ∀ e f, IsSelfAdjoint (W e f))
    (hW : ∀ e f, star (W e f) * W e f ≤ 1) :
    |∑ e, p e * rawEdgeBias ρ (π e) r (U e) (V e) (W e)| ^ 2 ≤
      ∑ e, p e * ∑ s, (noiseFactor r s)^2 * squareMass ρ π U V e s := by
  simpa only [rawEdgeBias_eq _ _ _ _ _ _ (hWodd _), fourierBias] using
    fourierBias_sq_le ρ p π U V W r hp hp1 hWherm hW

#print axioms rawEdgeBias_eq
#print axioms rawBias_sq_le

end Papers.LowTotalDegree.BCSHalting.ThreePlayerXORSampler
