module

public import Papers.LowTotalDegree.RevisedTensor.DilationGram
import Mathlib.Tactic

/-! A restricted two-sided replacement, retaining arbitrary coupled query weights. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H J I A B T : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype I] [Fintype A] [Fintype B] [Fintype T]

omit [Fintype H] [Fintype J] in
/-- Replace the two sides separately; the left and right outcome indices need not agree. -/
theorem rectangular_conjugation_difference (L L' : Matrix H N ℂ) (R R' : Matrix J N ℂ)
    (W : Matrix N N ℂ) :
    L * W * Rᴴ - L' * W * (R')ᴴ =
      (L - L') * W * Rᴴ + L' * W * (R - R')ᴴ := by
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Separate the two local errors of an ordered two-point replacement. -/
theorem localDilationError_pair (V : Matrix H N ℂ)
    (E F : Matrix H H ℂ) (K L : Matrix N N ℂ) :
    F * E * V - V * L * K =
      F * localDilationError V E K + localDilationError V F L * K := by
  simp only [localDilationError, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

omit [Fintype N] [Fintype I] [Fintype A] [Fintype B] in
/-- Weighted triangle inequality on rectangular arrays. -/
theorem rectSquare_weighted_triangle {K : Type*} [Fintype K]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (F G : T → K → Matrix H J ℂ) :
    √(∑ t, p t * ∑ k, rectSquare (F t k + G t k)) ≤
      √(∑ t, p t * ∑ k, rectSquare (F t k)) +
        √(∑ t, p t * ∑ k, rectSquare (G t k)) := by
  let emb (D : T → K → Matrix H J ℂ) : EuclideanSpace ℂ (T × (K × (J × H))) :=
    WithLp.toLp 2 fun u => (√(p u.1) : ℂ) * D u.1 u.2.1 u.2.2.2 u.2.2.1
  have hr (Y : Matrix H J ℂ) :
      rectSquare Y = ∑ j, ∑ i, Complex.normSq (Y i j) := by
    simp only [rectSquare, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hn (D : T → K → Matrix H J ℂ) :
      ‖emb D‖ ^ 2 = ∑ t, p t * ∑ k, rectSquare (D t k) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [emb, Fintype.sum_prod_type,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (hp _), Finset.mul_sum, hr]
  rw [← hn, ← hn, ← hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  have he : emb (fun t k => F t k + G t k) = emb F + emb G := by
    ext u
    simp only [emb, PiLp.add_apply, Matrix.add_apply, mul_add]
  rw [he]
  exact norm_add_le _ _

/-- A restriction can identify the two copies of an answer or prohibit an
answer pair. The upper bound uses complete independent families only after
relaxing that restriction. Coupled question weights are not changed. -/
theorem restricted_replacement [DecidableEq N]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (P P' : T → A → Matrix H N ℂ) (Q Q' : T → B → Matrix J N ℂ)
    (keep : T → Finset (I × (A × B))) (W : I → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hP : ∀ t, ∑ a, (P' t a)ᴴ * P' t a = 1)
    (hQ : ∀ t, ∑ b, (Q t b)ᴴ * Q t b = 1) :
    √(∑ t, p t * ∑ u ∈ keep t, rectSquare
      (P t u.2.1 * W u.1 * (Q t u.2.2)ᴴ - P' t u.2.1 * W u.1 * (Q' t u.2.2)ᴴ)) ≤
      √(∑ t, p t * ∑ a, rectSquare ((P t a - P' t a) * X)) +
        √(∑ t, p t * ∑ b, rectSquare ((Q t b - Q' t b) * X)) := by
  classical
  let L (t : T) (u : I × (A × B)) := (P t u.2.1 - P' t u.2.1) * W u.1 * (Q t u.2.2)ᴴ
  let R (t : T) (u : I × (A × B)) := P' t u.2.1 * W u.1 * (Q t u.2.2 - Q' t u.2.2)ᴴ
  let mask (F : T → (I × (A × B)) → Matrix H J ℂ) (t : T) (u : I × (A × B)) :=
    if u ∈ keep t then F t u else 0
  have hmask (F : T → (I × (A × B)) → Matrix H J ℂ) (t : T) :
      (∑ u, rectSquare (mask F t u)) = ∑ u ∈ keep t, rectSquare (F t u) := by
    rw [← show Finset.univ.filter (fun u => u ∈ keep t) = keep t by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter], Finset.sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : u ∈ keep t <;> simp [mask, h, rectSquare]
  have hsum (t : T) (u : I × (A × B)) : mask L t u + mask R t u =
      mask (fun t u => L t u + R t u) t u := by
    by_cases h : u ∈ keep t <;> simp [mask, h]
  have htri := rectSquare_weighted_triangle p hp (mask L) (mask R)
  simp only [hsum, hmask] at htri
  have hL (t : T) : (∑ u ∈ keep t, rectSquare (L t u)) ≤
      ∑ a, rectSquare ((P t a - P' t a) * X) := by
    refine (restrict_rectSquare_le (L t) (keep t)).trans ?_
    simp only [L, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact sum_le_sum fun a _ => complete_right_error (P t a - P' t a) W (Q t) (hQ t) hX hl
  have hR (t : T) : (∑ u ∈ keep t, rectSquare (R t u)) ≤
      ∑ b, rectSquare ((Q t b - Q' t b) * X) := by
    refine (restrict_rectSquare_le (R t) (keep t)).trans ?_
    simp only [R, Fintype.sum_prod_type]
    have he : (∑ i, ∑ a, ∑ b, rectSquare (P' t a * W i * (Q t b - Q' t b)ᴴ)) =
        ∑ b, ∑ i, ∑ a, rectSquare (P' t a * W i * (Q t b - Q' t b)ᴴ) := by
      calc
        _ = ∑ i, ∑ b, ∑ a, rectSquare (P' t a * W i * (Q t b - Q' t b)ᴴ) :=
          sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [he]
    exact sum_le_sum fun b _ => complete_left_error (Q t b - Q' t b) W (P' t) (hP t) hX hr
  simp only [rectangular_conjugation_difference]
  change √(∑ t, p t * ∑ u ∈ keep t, rectSquare (L t u + R t u)) ≤ _
  exact htri.trans (add_le_add
    (Real.sqrt_le_sqrt (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hL t) (hp t)))
    (Real.sqrt_le_sqrt (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hR t) (hp t))))

end Papers.LowTotalDegree.RevisedTensor
