module

public import Papers.LowTotalDegree.GridFullCheckMass
import Mathlib.Tactic

/-! Off-diagonal array comparison for subcomplete state-adjusted families. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder BigOperators

variable {N H J I A B T : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype I] [Fintype A] [Fintype B] [Fintype T]

omit [Fintype A] [Fintype T] in
private theorem capped_right_error [DecidableEq N]
    (Z : Matrix H N ℂ) (W : I → Matrix N N ℂ)
    (R : B → Matrix J N ℂ) (hR : (1 - ∑ b, (R b)ᴴ * R b).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    (∑ i, ∑ b, rectSquare (Z * W i * (R b)ᴴ)) ≤ rectSquare (Z * X) := by
  refine (sum_le_sum fun i _ => ?_).trans (state_gram_collapse Z W hX hl)
  rw [right_gram_collapse (Z * W i) R, rectSquare_trace_output]
  have hh := (Complex.nonneg_iff.mp (hR.mul_mul_conjTranspose_same (Z * W i)).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

/-- In a two-sided replacement only the first error term needs the
subcomplete right family. Its Gram deficit can only decrease that term. -/
theorem restricted_replacement_right_cap [DecidableEq N]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (P P' : T → A → Matrix H N ℂ) (Q Q' : T → B → Matrix J N ℂ)
    (keep : T → Finset (I × (A × B))) (W : I → Matrix N N ℂ)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    (hP : ∀ t, ∑ a, (P' t a)ᴴ * P' t a = 1)
    (hQ : ∀ t, (1 - ∑ b, (Q t b)ᴴ * Q t b).PosSemidef) :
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
    exact sum_le_sum fun a _ => capped_right_error (P t a - P' t a) W (Q t) (hQ t) hX hl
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


omit [Fintype H] [Fintype J] [Fintype B] in
/-- Off-diagonal comparison on independent answers, with a possibly
subcomplete state-adjusted list. -/
theorem off_diagonal_check_change [DecidableEq N] [DecidableEq A]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (K L : T → A → Matrix N N ℂ)
    (hK : ∀ t, ∑ a, (K t a)ᴴ * K t a = 1)
    (hL : ∀ t, (1 - ∑ a, (L t a)ᴴ * L t a).PosSemidef)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, ∑ a, ∑ b, if a ≠ b then
      rectSquare (L t a * W i * (L t b)ᴴ) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ a, ∑ b, if a ≠ b then
        rectSquare (K t a * W i * (K t b)ᴴ) else 0) +
      2 * √(∑ t, p t * ∑ a, rectSquare ((L t a - K t a) * X)) := by
  let F (t : T) (u : I × (A × A)) := L t u.2.1 * W u.1 * (L t u.2.2)ᴴ
  let G (t : T) (u : I × (A × A)) := K t u.2.1 * W u.1 * (K t u.2.2)ᴴ
  have h := rectSquare_masked_compare p hp (fun _ => singleMask I A) F G
  have hcost := restricted_replacement_right_cap p hp L K L K (fun _ => singleMask I A)
    W hX hl hr hK hL
  rw [← two_mul] at hcost
  have hmain := h.trans (add_le_add le_rfl hcost)
  have hsum (D : T → A → Matrix N N ℂ) (t : T) :
      (∑ u ∈ singleMask I A, rectSquare (D t u.2.1 * W u.1 * (D t u.2.2)ᴴ)) =
        ∑ i, ∑ a, ∑ b, if a ≠ b then rectSquare (D t a * W i * (D t b)ᴴ) else 0 :=
    singleMask_sum (fun i a b => rectSquare (D t a * W i * (D t b)ᴴ))
  simpa only [F, G, hsum] using hmain

end Papers.LowTotalDegree.Grid
