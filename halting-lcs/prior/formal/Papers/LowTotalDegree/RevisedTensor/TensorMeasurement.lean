module

public import Papers.LowTotalDegree.RevisedTensor.ProductLaw
public import Papers.LowTotalDegree.RevisedTensor.RectPartialPrediction
import Mathlib.Tactic

/-! Tensor products of measurements, averaging identities and independent loss. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {N N' H H' A A' Q Q' : Type*}
  [Fintype N] [Fintype N'] [Fintype H] [Fintype H'] [Fintype A] [Fintype A']
  [Fintype Q] [Fintype Q']

omit [Fintype N] [Fintype N'] in
theorem sum_kronecker_prod (E : A → Matrix N N ℂ) (F : A' → Matrix N' N' ℂ) :
    (∑ ab : A × A', E ab.1 ⊗ₖ F ab.2) = (∑ a, E a) ⊗ₖ (∑ b, F b) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

omit [Fintype N] [Fintype N'] in
theorem povm_kronecker [Finite N] [Finite N'] [DecidableEq N] [DecidableEq N']
    (E : A → Matrix N N ℂ) (F : A' → Matrix N' N' ℂ)
    (hE : Comparison.IsPOVM E) (hF : Comparison.IsPOVM F) :
    Comparison.IsPOVM (fun ab : A × A' => E ab.1 ⊗ₖ F ab.2) := by
  let _ := Fintype.ofFinite N
  let _ := Fintype.ofFinite N'
  refine ⟨fun ab => (hE.1 ab.1).kronecker (hF.1 ab.2), ?_⟩
  rw [sum_kronecker_prod E F, hE.2, hF.2, Matrix.one_kronecker_one]

theorem joint_trace_kronecker
    (Z : Matrix N H ℂ) (Z' : Matrix N' H' ℂ)
    (M : Matrix N N ℂ) (M' : Matrix N' N' ℂ) (B : Matrix H H ℂ) (B' : Matrix H' H' ℂ) :
    ((Z ⊗ₖ Z')ᴴ * (M ⊗ₖ M') * (Z ⊗ₖ Z') * (B ⊗ₖ B')).trace =
      (Zᴴ * M * Z * B).trace * ((Z')ᴴ * M' * Z' * B').trace := by
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem tensor_point_success (p : Q → ℝ) (p' : Q' → ℝ)
    (M : Q → A → Matrix N N ℂ) (M' : Q' → A' → Matrix N' N' ℂ)
    (B : Q → A → Matrix H H ℂ) (B' : Q' → A' → Matrix H' H' ℂ)
    (Z : Matrix N H ℂ) (Z' : Matrix N' H' ℂ)
    (hM' : ∀ x a, (M' x a).PosSemidef) (hB' : ∀ x a, (B' x a).PosSemidef) :
    (∑ x : Q × Q', (p x.1 * p' x.2) * ∑ a : A × A',
        ((Z ⊗ₖ Z')ᴴ * (M x.1 a.1 ⊗ₖ M' x.2 a.2) * (Z ⊗ₖ Z') *
          (B x.1 a.1 ⊗ₖ B' x.2 a.2)).trace.re) =
      (∑ x, p x * ∑ a, (Zᴴ * M x a * Z * B x a).trace.re) *
        ∑ x, p' x * ∑ a, ((Z')ᴴ * M' x a * Z' * B' x a).trace.re := by
  have him (x : Q') (a : A') : ((Z')ᴴ * M' x a * Z' * B' x a).trace.im = 0 :=
    trace_mul_hermitian_im H' ((hM' x a).conjTranspose_mul_mul_same Z').isHermitian
      (hB' x a).isHermitian
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    Complex.mul_re, him, mul_zero, sub_zero, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  rw [Finset.sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring


variable {S S' G G' : Type*} [Fintype S] [Fintype S'] [Fintype G] [Fintype G']

omit [Fintype N] [Fintype N'] [Fintype A] [Fintype A'] [Fintype Q] [Fintype Q']
  [Fintype S] [Fintype S'] in
open scoped Classical in
theorem product_grouped_effect [DecidableEq A] [DecidableEq A']
    (f : S → Q → G → A) (g : S' → Q' → G' → A')
    (B : S → G → Matrix N N ℂ) (B' : S' → G' → Matrix N' N' ℂ)
    (s : S × S') (x : Q × Q') (a : A × A') :
    (∑ h ∈ univ.filter (fun h : G × G' => productEval f g s x h = a),
      B s.1 h.1 ⊗ₖ B' s.2 h.2) =
        (∑ h ∈ univ.filter (fun h => f s.1 x.1 h = a.1), B s.1 h) ⊗ₖ
        (∑ h ∈ univ.filter (fun h => g s.2 x.2 h = a.2), B' s.2 h) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← sum_kronecker_prod]
  refine sum_congr rfl fun h _ => ?_
  by_cases h₁ : f s.1 x.1 h.1 = a.1 <;> by_cases h₂ : g s.2 x.2 h.2 = a.2 <;>
    simp only [productEval, Prod.ext_iff, h₁, h₂, ite_true, ite_false, and_true,
      and_false, Matrix.zero_kronecker, Matrix.kronecker_zero]

omit [Fintype N] [Fintype N'] [Fintype A] [Fintype A'] in
open scoped Classical in
theorem product_average [DecidableEq A] [DecidableEq A']
    (l : CommonBlockLaw S Q) (r : CommonBlockLaw S' Q')
    (f : S → Q → G → A) (g : S' → Q' → G' → A')
    (B : S → G → Matrix N N ℂ) (B' : S' → G' → Matrix N' N' ℂ)
    (M : Q → A → Matrix N N ℂ) (M' : Q' → A' → Matrix N' N' ℂ)
    (hl : ∀ x a, (∑ s, (l.marginal s x : ℂ) •
        ∑ h ∈ univ.filter (fun h => f s x h = a), B s h) = (l.point x : ℂ) • M x a)
    (hr : ∀ x a, (∑ s, (r.marginal s x : ℂ) •
        ∑ h ∈ univ.filter (fun h => g s x h = a), B' s h) = (r.point x : ℂ) • M' x a)
    (x : Q × Q') (a : A × A') :
    (∑ s, ((l.prod r).marginal s x : ℂ) •
        ∑ h ∈ univ.filter (fun h : G × G' => productEval f g s x h = a),
          B s.1 h.1 ⊗ₖ B' s.2 h.2) =
      ((l.prod r).point x : ℂ) • (M x.1 a.1 ⊗ₖ M' x.2 a.2) := by
  let E (s : S) := (l.marginal s x.1 : ℂ) •
    ∑ h ∈ univ.filter (fun h => f s x.1 h = a.1), B s h
  let E' (s : S') := (r.marginal s x.2 : ℂ) •
    ∑ h ∈ univ.filter (fun h => g s x.2 h = a.2), B' s h
  calc
    _ = ∑ s : S × S', E s.1 ⊗ₖ E' s.2 := by
      refine sum_congr rfl fun s _ => ?_
      simp only [product_grouped_effect, E, E', CommonBlockLaw.prod, Complex.ofReal_mul,
        Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      rw [mul_comm]
    _ = (∑ s, E s) ⊗ₖ (∑ s, E' s) := sum_kronecker_prod E E'
    _ = _ := by
      simp only [E, E', hl, hr, CommonBlockLaw.prod, Complex.ofReal_mul, Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul]
      rw [mul_comm]

end Papers.LowTotalDegree.RevisedTensor
