module

public import Papers.LowTotalDegree.RevisedTensor.PowerIndex
import Mathlib.Tactic

/-! Tensor powers of coefficients, effects and the common block law. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

variable {N H S Q A G : Type*} [Fintype N] [Fintype H] [Fintype S] [Fintype Q]

def matrixPower (Z : Matrix N H ℂ) :
    (n : ℕ) → Matrix (PowerIndex N n) (PowerIndex H n) ℂ
  | 0 => Matrix.of fun _ _ => 1
  | n + 1 => Z ⊗ₖ matrixPower Z n

def effectPower (M : Q → A → Matrix N N ℂ) :
    (k : ℕ) → PowerIndex Q k → PowerIndex A k → Matrix (PowerIndex N k) (PowerIndex N k) ℂ
  | 0, _, _ => Matrix.of fun _ _ => 1
  | n + 1, (x, xs), (a, as) => M x a ⊗ₖ effectPower M n xs as

def evalPower (f : S → Q → G → A) :
    (k : ℕ) → PowerIndex S k → PowerIndex Q k → PowerIndex G k → PowerIndex A k
  | 0, _, _, _ => ULift.up ()
  | n + 1, (s, ss), (x, xs), (a, as) => (f s x a, evalPower f n ss xs as)

noncomputable def lawPower (l : CommonBlockLaw S Q) :
    (k : ℕ) → CommonBlockLaw (PowerIndex S k) (PowerIndex Q k)
  | 0 => {
      point := fun _ => 1
      point_nonneg := fun _ => zero_le_one
      point_total := by simp only [Fintype.sum_unique]
      joint := fun _ _ _ => 1
      joint_nonneg := fun _ _ _ => zero_le_one
      marginal := fun _ _ => 1
      marginal_nonneg := fun _ _ => zero_le_one
      marginal_point := by intro; simp only [Fintype.sum_unique]
      marginal_last := by intros; simp only [Fintype.sum_unique]
      marginal_middle := by intros; simp only [Fintype.sum_unique]
      independent := by intros; simp only [Fintype.sum_unique, one_mul] }
  | n + 1 => l.prod (lawPower l n)

theorem lawPower_collision (l : CommonBlockLaw S Q) (f : S → Q → G → A)
    (h : l.HasCollision f) (n : ℕ) : (lawPower l n).HasCollision (evalPower f n) := by
  induction n with
  | zero =>
    intro _ _ _ _ hne
    exact (hne rfl).elim
  | succ n ih => exact h.prod ih

omit [Fintype N] [Fintype H] [Fintype Q] in
theorem effectPower_povm [Finite N] [DecidableEq N] [Fintype A]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x)) (n : ℕ) :
    ∀ x, Comparison.IsPOVM (effectPower M n x) := by
  let _ := Fintype.ofFinite N
  induction n with
  | zero =>
    intro x
    have he (a : PowerIndex A 0) : effectPower M 0 x a = 1 := by
      ext i j
      rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
      rfl
    exact ⟨fun a => by rw [he]; exact Matrix.PosSemidef.one,
      by simp only [he, Fintype.sum_unique]⟩
  | succ n ih =>
    intro x
    exact povm_kronecker (M x.1) (effectPower M n x.2) (hM _) (ih _)

omit [Fintype S] [Fintype Q] in
theorem matrixPower_trace (Z : Matrix N H ℂ) (n : ℕ) :
    ((matrixPower Z n)ᴴ * matrixPower Z n).trace = (Zᴴ * Z).trace ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.trace, Matrix.diag_apply, Fintype.sum_unique,
      Matrix.mul_apply, Matrix.conjTranspose_apply, matrixPower]
    change star (1 : ℂ) * 1 = 1
    simp only [star_one, one_mul]
  | succ n ih =>
    change ((Z ⊗ₖ matrixPower Z n)ᴴ * (Z ⊗ₖ matrixPower Z n)).trace = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      ih, pow_succ']


omit [Fintype N] [Fintype H] in
open scoped Classical in
theorem power_average [Fintype G] [DecidableEq A] (l : CommonBlockLaw S Q) (f : S → Q → G → A)
    (B : S → G → Matrix N N ℂ) (M : Q → A → Matrix N N ℂ)
    (h : ∀ x a, (∑ s, (l.marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) = (l.point x : ℂ) • M x a)
    (n : ℕ) : ∀ x a, (∑ s, ((lawPower l n).marginal s x : ℂ) •
        ∑ g ∈ univ.filter (fun g => evalPower f n s x g = a), effectPower B n s g) =
      ((lawPower l n).point x : ℂ) • effectPower M n x a := by
  induction n with
  | zero =>
    intro x a
    have h0 (s : PowerIndex S 0) (g : PowerIndex G 0) : evalPower f 0 s x g = a :=
      Subsingleton.elim _ _
    simp only [lawPower, effectPower, Complex.ofReal_one, h0, Finset.filter_true, one_smul,
      Fintype.sum_unique]
  | succ n ih =>
    exact product_average l (lawPower l n) f (evalPower f n) B (effectPower B n)
      M (effectPower M n) h ih

theorem power_point_success [Fintype A] [DecidableEq N] [DecidableEq H]
    (l : CommonBlockLaw S Q) (M : Q → A → Matrix N N ℂ) (B : Q → A → Matrix H H ℂ)
    (hM : ∀ x, Comparison.IsPOVM (M x)) (hB : ∀ x, Comparison.IsPOVM (B x))
    (Z : Matrix N H ℂ) (n : ℕ) :
    (∑ x, (lawPower l n).point x * ∑ a,
      ((matrixPower Z n)ᴴ * effectPower M n x a * matrixPower Z n *
        effectPower B n x a).trace.re) =
      (∑ x, l.point x * ∑ a, (Zᴴ * M x a * Z * B x a).trace.re) ^ n := by
  induction n with
  | zero =>
    simp only [lawPower, one_mul, Fintype.sum_unique, pow_zero, matrixPower, effectPower,
      Matrix.trace, Matrix.diag_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_unique,
       star_one, one_mul,
      Complex.one_re]
  | succ n ih =>
    have h := tensor_point_success l.point (lawPower l n).point M (effectPower M n)
      B (effectPower B n) Z (matrixPower Z n)
      (fun x a => (effectPower_povm M hM n x).1 a)
      (fun x a => (effectPower_povm B hB n x).1 a)
    rw [ih] at h
    rw [pow_succ']
    change (∑ x : Q × PowerIndex Q n, (l.point x.1 * (lawPower l n).point x.2) *
      ∑ a : A × PowerIndex A n,
        ((Z ⊗ₖ matrixPower Z n)ᴴ * (M x.1 a.1 ⊗ₖ effectPower M n x.2 a.2) *
          (Z ⊗ₖ matrixPower Z n) * (B x.1 a.1 ⊗ₖ effectPower B n x.2 a.2)).trace.re) = _
    exact h

end Papers.LowTotalDegree.RevisedTensor
