module

public import Papers.LowTotalDegree.RevisedTensor.DilationPair
public import Papers.LowTotalDegree.Dilation
import Mathlib.Tactic

/-! Grouping outcomes of the same Naimark dilation at several points. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N G A : Type*} [Fintype N] [Fintype G] [Fintype A] [DecidableEq A]
  [DecidableEq N] [DecidableEq G]

/-- Diagonal projection onto all fine coordinates with the given answer. -/
def groupedE (f : G → A) (a : A) : Matrix (N × G) (N × G) ℂ :=
  diagonal fun i => if f i.2 = a then 1 else 0

omit [Fintype N] [Fintype G] [Fintype A] in
theorem groupedE_adjoint (f : G → A) (a : A) :
    (groupedE (N := N) f a)ᴴ = groupedE f a := by
  rw [groupedE, diagonal_conjTranspose]
  congr 1
  ext i
  by_cases h : f i.2 = a <;> simp [h]

omit [Fintype A] in
theorem groupedE_sq (f : G → A) (a : A) :
    groupedE (N := N) f a * groupedE f a = groupedE f a := by
  simp only [groupedE, diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : f i.2 = a <;> simp [h]

omit [Fintype N] [Fintype G] in
theorem groupedE_complete (f : G → A) : (∑ a, groupedE (N := N) f a) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, groupedE]
  · simp [Matrix.sum_apply, groupedE, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

omit [Fintype N] [Fintype A] in
theorem groupedE_fine (f : G → A) (a : A) :
    groupedE (N := N) f a = ∑ g ∈ univ.filter (fun g => f g = a),
      Dilation.naimarkE (n := N) g := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hf : f i.2 = a <;>
      simp [groupedE, Dilation.naimarkE, Matrix.sum_apply, hf]
  · simp [groupedE, Dilation.naimarkE, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]

omit [Fintype A] in
theorem groupedE_compress (f : G → A) (a : A)
    {B : G → Matrix N N ℂ} (hB : Comparison.IsPOVM B) :
    (Dilation.naimarkV B)ᴴ * groupedE f a * Dilation.naimarkV B =
      ∑ g ∈ univ.filter (fun g => f g = a), B g := by
  rw [groupedE_fine, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun g _ => (Dilation.naimark hB).2.2.2 g

omit [DecidableEq N] [DecidableEq G] [Fintype A] in
/-- Rectangular squared norm as a sum over entries. -/
theorem rectSquare_entries (Y : Matrix N G ℂ) :
    rectSquare Y = ∑ j, ∑ i, Complex.normSq (Y i j) := by
  simp only [rectSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

omit [Fintype A] in
/-- A diagonal sandwich simply keeps the entries with the specified answer pair. -/
theorem groupedE_sandwich (f : G → A) (a b : A)
    (Y : Matrix (N × G) (N × G) ℂ) (i j : N × G) :
    (groupedE (N := N) f a * Y * groupedE f b : Matrix (N × G) (N × G) ℂ) i j =
      if f i.2 = a ∧ f j.2 = b then Y i j else 0 := by
  simp only [groupedE, mul_diagonal, diagonal_mul]
  by_cases hi : f i.2 = a <;> by_cases hj : f j.2 = b <;> simp [hi, hj]

omit [Fintype A] in
/-- Two groupings on the same dilation keep the intersection of their entry masks. -/
theorem groupedE_pair_sandwich (f h : G → A) (a b c : A)
    (Y : Matrix (N × G) (N × G) ℂ) (i j : N × G) :
    (groupedE (N := N) h b * groupedE f a * Y * (groupedE h c * groupedE f a)ᴴ
      : Matrix (N × G) (N × G) ℂ) i j =
      if f i.2 = a ∧ f j.2 = a ∧ h i.2 = b ∧ h j.2 = c then Y i j else 0 := by
  simp only [conjTranspose_mul, groupedE_adjoint, mul_assoc]
  simp only [groupedE, Matrix.diagonal_mul]
  by_cases hi : f i.2 = a <;> by_cases hj : f j.2 = a <;>
    by_cases hb : h i.2 = b <;> by_cases hc : h j.2 = c <;> simp [hi, hj, hb, hc]

omit [Fintype A] [DecidableEq A] [DecidableEq G] in
/-- Conjugation by a rectangular isometry preserves unnormalized squared mass. -/
theorem rectSquare_isometry (V : Matrix G N ℂ) (hV : Vᴴ * V = 1) (Y : Matrix N N ℂ) :
    rectSquare (V * Y * Vᴴ) = rectSquare Y := by
  unfold rectSquare
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : (V * (Yᴴ * Vᴴ)) * (V * Y * Vᴴ) = V * (Yᴴ * Y * Vᴴ) := by
    calc
      _ = V * (Yᴴ * (Vᴴ * V) * Y * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc (Yᴴ * Y) Vᴴ V, hV, Matrix.mul_one]

/-- The dilation budget for actual grouped block POVMs, given the one-point law
as a joint mass and the definition of the point POVM by conditional averaging. -/
theorem grouped_naimark_error_budget {S Q : Type*} [Fintype S] [Fintype Q]
    (r : Q → S → ℝ) (p : Q → ℝ) (hr : ∀ x, ∑ s, r x s = p x)
    (hp : ∑ x, p x = 1) (hp₀ : ∀ x, 0 ≤ p x)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ)
    (hB : ∀ s, Comparison.IsPOVM (B s))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ s, (r x s : ℂ) • ∑ g ∈ univ.filter (fun g => f s x g = a), B s g) =
      (p x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) :
    (∑ x, ∑ s, r x s * ∑ a, rectSquare
      (localDilationError (Dilation.naimarkV (B s)) (groupedE (f s x) a)
        (CFC.sqrt (M x a)) * X)) ≤ 2 * blockDefect p M X := by
  exact dilation_error_budget r p hr hp hp₀ (fun s => Dilation.naimarkV (B s))
    (fun s => (Dilation.naimark (hB s)).1) (fun s x a => groupedE (f s x) a)
    (fun s x a => groupedE_adjoint (f s x) a) (fun s x a => groupedE_sq (f s x) a)
    M (fun x a => (hM x).1 a) (fun x => (hM x).2)
    (fun x a => by
      refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (havg x a)
      exact congrArg (fun Y : Matrix N N ℂ => (r x s : ℂ) • Y)
        (groupedE_compress (f s x) a (hB s))) hX

end Papers.LowTotalDegree.RevisedTensor
