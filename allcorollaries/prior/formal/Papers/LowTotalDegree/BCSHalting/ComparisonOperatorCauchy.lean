module

public import Papers.LowTotalDegree.BCSHalting.ComparisonFourierStrategy
public import Papers.LowTotalDegree.BCSHalting.GameTranspose
public import Papers.LowTotalDegree.RevisedTensor.EnvelopeCost
import Mathlib.Tactic

/-! Weighted operator Cauchy–Schwarz in the original state, including singular densities. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy

open Matrix QuantumParallelRepetition
open Papers.LowTotalDegree.RevisedTensor
open scoped ComplexOrder MatrixOrder Kronecker

variable {T A N : Type} [Fintype T] [Fintype A] [Fintype N]

/-- The real density pairing. -/
noncomputable def expect (ρ : DensityMatrix N) (X : Matrix N N ℂ) : ℝ :=
  (ρ.matrix * X).trace.re

/-- Trace form of the density pairing. -/
theorem trace_eq_expect (ρ : DensityMatrix N) (X : Matrix N N ℂ) :
    (ρ.matrix * X).trace.re = expect ρ X := rfl

/-- Reversing the order of Hermitian factors preserves the real pairing. -/
theorem expect_adjoint (ρ : DensityMatrix N) (X : Matrix N N ℂ) :
    expect ρ Xᴴ = expect ρ X := by
  have he : ρ.matrix * Xᴴ = (X * ρ.matrix)ᴴ := by
    rw [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq]
  unfold expect
  rw [he, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re,
    Matrix.trace_mul_comm X]

open Classical in
/-- Inserting the square root on the right realizes the density pairing
as the Hilbert–Schmidt pairing, without requiring invertibility. -/
theorem trace_pair_sqrt (ρ : DensityMatrix N) (U V : Matrix N N ℂ) :
    (((U * CFC.sqrt ρ.matrix)ᴴ) * (V * CFC.sqrt ρ.matrix)).trace.re =
      expect ρ (Uᴴ * V) := by
  let K := CFC.sqrt ρ.matrix
  have hK : K.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK₂ : K * K = ρ.matrix := CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg
  change ((U * K)ᴴ * (V * K)).trace.re = _
  rw [Matrix.conjTranspose_mul, hK.eq]
  have he : K * Uᴴ * (V * K) = K * ((Uᴴ * V) * K) := by simp only [mul_assoc]
  rw [he, Matrix.trace_mul_comm K, mul_assoc (Uᴴ * V) K K, hK₂,
    Matrix.trace_mul_comm (Uᴴ * V)]
  rfl

/-- Weighted Cauchy–Schwarz for finite arrays of operators, with the absolute value
on the real pairing. Weights may vanish and the state may be singular. -/
theorem abs_weighted_pair_le (ρ : DensityMatrix N) (p : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (U V : T → A → Matrix N N ℂ) :
    |∑ t, p t * ∑ a, expect ρ ((U t a)ᴴ * V t a)| ≤
      √(∑ t, p t * ∑ a, expect ρ ((U t a)ᴴ * U t a)) *
      √(∑ t, p t * ∑ a, expect ρ ((V t a)ᴴ * V t a)) := by
  classical
  have h (W : T → A → Matrix N N ℂ) :
      (∑ t, p t * ∑ a, expect ρ ((U t a)ᴴ * W t a)) ≤
        √(∑ t, p t * ∑ a, expect ρ ((U t a)ᴴ * U t a)) *
        √(∑ t, p t * ∑ a, expect ρ ((W t a)ᴴ * W t a)) := by
    simpa only [rectSquare, trace_pair_sqrt] using
      weighted_trace_cauchy p hp (fun t a => U t a * CFC.sqrt ρ.matrix)
        (fun t a => W t a * CFC.sqrt ρ.matrix)
  apply abs_le.mpr
  refine ⟨?_, h V⟩
  have hn := h (fun t a => -(V t a))
  simp only [conjTranspose_neg, mul_neg, neg_mul, neg_neg, expect,
    Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib] at hn
  exact neg_le.mp hn

open Classical in
/-- Split an ordered term consisting of two factors on Bob and one on Alice.
No relationship between the two Bob factors is used. -/
theorem abs_weighted_kronecker_pair_le
    {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (D : T → A → Matrix n n ℂ) (R S : T → A → Matrix m m ℂ)
    (hR : ∀ t a, (R t a).IsHermitian) {v : ℝ}
    (henergy : (∑ t, p t * ∑ a, expect ρ (1 ⊗ₖ ((R t a)ᴴ * R t a))) ≤ 1)
    (hmass : (∑ t, p t * ∑ a,
      expect ρ (((D t a)ᴴ * D t a) ⊗ₖ ((S t a)ᴴ * S t a))) ≤ v) :
    |∑ t, p t * ∑ a, expect ρ (D t a ⊗ₖ (R t a * S t a))| ≤ √v := by
  let U : T → A → Matrix (n × m) (n × m) ℂ := fun t a => 1 ⊗ₖ R t a
  let V : T → A → Matrix (n × m) (n × m) ℂ := fun t a => D t a ⊗ₖ S t a
  have hUV (t : T) (a : A) : (U t a)ᴴ * V t a = D t a ⊗ₖ (R t a * S t a) := by
    simp only [U, V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (hR t a).eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hUU (t : T) (a : A) : (U t a)ᴴ * U t a = 1 ⊗ₖ ((R t a)ᴴ * R t a) := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hVV (t : T) (a : A) : (V t a)ᴴ * V t a =
      ((D t a)ᴴ * D t a) ⊗ₖ ((S t a)ᴴ * S t a) := by
    simp only [V, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hc := abs_weighted_pair_le ρ p hp U V
  simp only [hUV, hUU, hVV] at hc
  refine hc.trans ?_
  simpa only [Real.sqrt_one, one_mul] using
    mul_le_mul (Real.sqrt_le_sqrt henergy) (Real.sqrt_le_sqrt hmass)
      (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ √1)

open Classical in
/-- Parseval and positivity give the normalized free-frequency energy estimate. -/
theorem fourier_energy_le_one
    {F I n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [Fintype I] [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (R : (I → F) → Matrix m m ℂ)
    (hR : ∀ i, star (R i) * R i ≤ 1) :
    (∑ a, expect ρ (1 ⊗ₖ ((TraceCharacter.coeff R a)ᴴ * TraceCharacter.coeff R a))) ≤ 1 := by
  have hsum := TraceCharacter.sum_fourierEffects_le_one R hR
  have hplus : (1 ⊗ₖ (∑ a, star (TraceCharacter.coeff R a) *
      TraceCharacter.coeff R a) : Matrix (n × m) (n × m) ℂ) ≤ 1 := by
    rw [← Matrix.one_kronecker_one]
    exact TraceCharacter.kronecker_mono_effect zero_le_one
      (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _) le_rfl hsum
  have h := trace_mul_posSemidef_nonneg ρ.positive
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hplus))
  have hsplit : (1 ⊗ₖ (∑ a, star (TraceCharacter.coeff R a) *
      TraceCharacter.coeff R a) : Matrix (n × m) (n × m) ℂ) =
      ∑ a, 1 ⊗ₖ (star (TraceCharacter.coeff R a) *
        TraceCharacter.coeff R a) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hsplit] at h
  simp only [mul_sub, mul_one, trace_sub, Complex.sub_re, ρ.trace_one, Complex.one_re,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  exact sub_nonneg.mp h

open Classical in
/-- The first two positional Fourier estimates. The free Fourier index comes
from the question on the first register. The two noncommuting factors on the
second register are kept in their displayed order. -/
theorem abs_graph_fourier_ordered_le
    {F I J X Y n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype n] [Fintype m]
    (G : Game X Y (I → F) (J → F)) (ρ : DensityMatrix (n × m))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (D : X → (I → F) → Matrix n n ℂ)
    (R : X → (I → F) → Matrix m m ℂ)
    (S : Y → (J → F) → Matrix m m ℂ)
    (hD : ∀ x i, star (D x i) * D x i ≤ 1)
    (hR : ∀ x i, star (R x i) * R x i ≤ 1)
    (hRh : ∀ x i, (R x i).IsHermitian)
    (hS : ∀ y i, star (S y i) * S y i ≤ 1) :
    |∑ x, ∑ y, G.questionWeight x y * ∑ a, expect ρ
      (TraceCharacter.coeff (D x) a ⊗ₖ
        (TraceCharacter.coeff (R x) a * TraceCharacter.coeff (S y) (f x y a)))| ≤
      √(entangledValue G) := by
  let p (t : X × Y) := G.questionWeight t.1 t.2
  have henergy : (∑ t, p t * ∑ a,
      expect ρ (1 ⊗ₖ ((TraceCharacter.coeff (R t.1) a)ᴴ *
        TraceCharacter.coeff (R t.1) a))) ≤ 1 := by
    simp only [Fintype.sum_prod_type, p]
    calc
      _ ≤ ∑ x, ∑ y, G.questionWeight x y * 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (fourier_energy_le_one ρ (R x) (hR x)) (G.weight_nonneg x y)
      _ = 1 := by simpa only [mul_one] using G.weight_normalized
  have hc := abs_weighted_kronecker_pair_le ρ p (fun t => G.weight_nonneg t.1 t.2)
    (fun t a => TraceCharacter.coeff (D t.1) a)
    (fun t a => TraceCharacter.coeff (R t.1) a)
    (fun t a => TraceCharacter.coeff (S t.2) (f t.1 t.2 a))
    (fun t a => by
      change star (TraceCharacter.coeff (R t.1) a) = _
      rw [TraceCharacter.star_coeff]
      congr 1
      funext i
      exact (hRh t.1 i).eq) henergy
    (show _ ≤ entangledValue G from by
      simpa only [Fintype.sum_prod_type, p, expect, star_eq_conjTranspose] using
        TraceCharacter.fourier_graph_mass_le_value G ρ f hG D S hD hS)
  simpa only [Fintype.sum_prod_type, p] using hc

/-- Simultaneously swapping the state and the product factors preserves the pairing. -/
theorem expect_swap_kronecker {n m : Type} [Fintype n] [Fintype m]
    (ρ : DensityMatrix (n × m)) (U : Matrix n n ℂ) (V : Matrix m m ℂ) :
    expect (GameTranspose.swapDensity ρ) (V ⊗ₖ U) = expect ρ (U ⊗ₖ V) := by
  let E := Equiv.prodComm m n
  have h : V ⊗ₖ U = (U ⊗ₖ V).submatrix E E := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm _ _
  rw [h]
  change ((ρ.matrix.submatrix E E) * (U ⊗ₖ V).submatrix E E).trace.re = _
  rw [Matrix.submatrix_mul_equiv, GameTranspose.trace_submatrix_self]
  rfl

open Classical in
/-- The third positional bound. Here the free answer is on Bob's side
before changing roles; the proof swaps the density and its associated
factors, and compares the accepted mass to the original directed graph. -/
theorem abs_graph_fourier_swapped_le
    {F I J X Y n m : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype n] [Fintype m]
    (G : Game X Y (I → F) (J → F)) (ρ : DensityMatrix (m × n))
    (f : X → Y → (I → F) → (J → F))
    (hG : ∀ x y a b, G.predicate x y a b = true ↔ b = f x y a)
    (D : Y → (J → F) → Matrix m m ℂ)
    (R S : X → (I → F) → Matrix n n ℂ)
    (hD : ∀ y i, star (D y i) * D y i ≤ 1)
    (hR : ∀ x i, star (R x i) * R x i ≤ 1)
    (hRh : ∀ x i, (R x i).IsHermitian)
    (hS : ∀ x i, star (S x i) * S x i ≤ 1) :
    |∑ x, ∑ y, G.questionWeight x y * ∑ a, expect ρ
      (TraceCharacter.coeff (D y) (f x y a) ⊗ₖ
        (TraceCharacter.coeff (R x) a * TraceCharacter.coeff (S x) a))| ≤
      √(entangledValue G) := by
  let ρ' := GameTranspose.swapDensity ρ
  let p (t : X × Y) := G.questionWeight t.1 t.2
  have henergy : (∑ t, p t * ∑ a,
      expect ρ (1 ⊗ₖ ((TraceCharacter.coeff (R t.1) a)ᴴ *
        TraceCharacter.coeff (R t.1) a))) ≤ 1 := by
    simp only [Fintype.sum_prod_type, p]
    calc
      _ ≤ ∑ x, ∑ y, G.questionWeight x y * 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (fourier_energy_le_one ρ (R x) (hR x))
            (G.weight_nonneg x y)
      _ = 1 := by simpa only [mul_one] using G.weight_normalized
  have hc := abs_weighted_kronecker_pair_le ρ p (fun t => G.weight_nonneg t.1 t.2)
    (fun t a => TraceCharacter.coeff (D t.2) (f t.1 t.2 a))
    (fun t a => TraceCharacter.coeff (R t.1) a)
    (fun t a => TraceCharacter.coeff (S t.1) a)
    (fun t a => by
      change star (TraceCharacter.coeff (R t.1) a) = _
      rw [TraceCharacter.star_coeff]
      congr 1
      funext i
      exact (hRh t.1 i).eq) henergy
    (show _ ≤ entangledValue G from by
      have h := TraceCharacter.fourier_graph_mass_le_value G ρ' f hG S D hS hD
      simpa only [Fintype.sum_prod_type, p, trace_eq_expect, ρ', expect_swap_kronecker,
        star_eq_conjTranspose] using h)
  simpa only [Fintype.sum_prod_type, p] using hc

end Papers.LowTotalDegree.BCSHalting.ComparisonOperatorCauchy
