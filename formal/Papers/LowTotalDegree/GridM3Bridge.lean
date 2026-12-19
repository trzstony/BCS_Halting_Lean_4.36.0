module

public import Papers.LowTotalDegree.GridLiftVariation
public import Papers.LowTotalDegree.RevisedTensor.DilationCollision
import Mathlib.Tactic

/-! Exact M3 adaptation: expose the compressed local lift error, the
commutator cost, and the ideal mask norm as distinct premises. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped ComplexOrder MatrixOrder BigOperators

variable {N H A T I : Type*}
  [Fintype N] [Fintype H] [Fintype A] [Fintype T] [Fintype I]

omit [Fintype I] in
/-- One-sided replacement cost at the compressed state. The order of the point
Kraus factors matches the manuscript: first x, then z. -/
theorem ordered_lift_budget [DecidableEq N] [DecidableEq H]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (V : T → Matrix H N ℂ) (E F : T → A → Matrix H H ℂ)
    (K L : T → A → Matrix N N ℂ)
    (hF : ∀ t, ∑ b, (F t b)ᴴ * F t b = 1)
    (hK : ∀ t a, (K t a).IsHermitian) (hsK : ∀ t, ∑ a, K t a * K t a = 1)
    (hZ : ∀ t, ((4 : ℂ) • (1 : Matrix N N ℂ) -
      ∑ b, (localDilationError (V t) (F t b) (L t b))ᴴ *
        localDilationError (V t) (F t b) (L t b)).PosSemidef)
    (X : Matrix N N ℂ) {b₀ dz : ℝ}
    (h₁ : √(∑ t, p t * ∑ a, rectSquare (localDilationError (V t) (E t a) (K t a) * X)) ≤ b₀)
    (h₂ : √(∑ t, p t * ∑ b, rectSquare (localDilationError (V t) (F t b) (L t b) * X)) ≤ b₀)
    (h₃ : (∑ t, p t * ∑ a, rectSquare (K t a * X - X * K t a)) ≤ 2 * dz) :
    √(∑ t, p t * ∑ ab : A × A, rectSquare
      ((V t * (L t ab.2 * K t ab.1) - F t ab.2 * E t ab.1 * V t) * X)) ≤
        2 * b₀ + 2 * √(2 * dz) := by
  have hf (t : T) (ab : A × A) :
      rectSquare ((V t * (L t ab.2 * K t ab.1) - F t ab.2 * E t ab.1 * V t) * X) =
        rectSquare ((F t ab.2 * localDilationError (V t) (E t ab.1) (K t ab.1) +
          localDilationError (V t) (F t ab.2) (L t ab.2) * K t ab.1) * X) := by
    rw [← localDilationError_pair, ← neg_sub, Matrix.neg_mul, rectSquare_neg]
    simp only [Matrix.mul_assoc]
  simp only [hf, Fintype.sum_prod_type]
  refine (pair_error_budget p hp
    (fun t a => localDilationError (V t) (E t a) (K t a))
    (fun t b => localDilationError (V t) (F t b) (L t b))
    F K hF hK hsK 4 hZ X).trans ?_
  have hc := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 4))
  simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by norm_num] at hc ⊢
  linarith

omit [Fintype I] in
/-- One-sided replacement when only the sum of the two local costs is
available. This is the form used by an ordered verifier with a hidden slot. -/
theorem ordered_lift_budget_sum [DecidableEq N] [DecidableEq H]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (V : T → Matrix H N ℂ) (E F : T → A → Matrix H H ℂ)
    (K L : T → A → Matrix N N ℂ)
    (hF : ∀ t, ∑ b, (F t b)ᴴ * F t b = 1)
    (hK : ∀ t a, (K t a).IsHermitian) (hsK : ∀ t, ∑ a, K t a * K t a = 1)
    (hZ : ∀ t, ((4 : ℂ) • (1 : Matrix N N ℂ) -
      ∑ b, (localDilationError (V t) (F t b) (L t b))ᴴ *
        localDilationError (V t) (F t b) (L t b)).PosSemidef)
    (X : Matrix N N ℂ) {b dz : ℝ}
    (h₁₂ : √(∑ t, p t * ∑ a, rectSquare (localDilationError (V t) (E t a) (K t a) * X)) +
      √(∑ t, p t * ∑ a, rectSquare (localDilationError (V t) (F t a) (L t a) * X)) ≤ b)
    (h₃ : (∑ t, p t * ∑ a, rectSquare (K t a * X - X * K t a)) ≤ 2 * dz) :
    √(∑ t, p t * ∑ ab : A × A, rectSquare
      ((V t * (L t ab.2 * K t ab.1) - F t ab.2 * E t ab.1 * V t) * X)) ≤
        b + 2 * √(2 * dz) := by
  have hf (t : T) (ab : A × A) :
      rectSquare ((V t * (L t ab.2 * K t ab.1) - F t ab.2 * E t ab.1 * V t) * X) =
        rectSquare ((F t ab.2 * localDilationError (V t) (E t ab.1) (K t ab.1) +
          localDilationError (V t) (F t ab.2) (L t ab.2) * K t ab.1) * X) := by
    rw [← localDilationError_pair, ← neg_sub, Matrix.neg_mul, rectSquare_neg]
    simp only [Matrix.mul_assoc]
  simp only [hf, Fintype.sum_prod_type]
  refine (pair_error_budget p hp
    (fun t a => localDilationError (V t) (E t a) (K t a))
    (fun t b => localDilationError (V t) (F t b) (L t b))
    F K hF hK hsK 4 hZ X).trans ?_
  have hc := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 4))
  simp only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by norm_num] at hc ⊢
  linarith

/-- Quantitative M3 comparison of the two actual restricted lists.
The remaining ideal-mask premise is the bound for the squared-mass norm on
entries agreeing at x and disagreeing at z; the grid variation estimate
provides this bound via the one-direction mask inequality. -/
theorem checked_list_m3 [DecidableEq N] [DecidableEq A]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (P E : T → A × A → Matrix H N ℂ)
    (hP : ∀ t, ∑ a, (P t a)ᴴ * P t a = 1)
    (hE : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    {m α d dz ε θ b₀ : ℝ}
    (hd : 0 ≤ d) (hsmall : 64 * m * α ≤ 1)
    (hθ : θ ≤ 2 * √ε) (hb : b₀ ≤ θ + 2 * √dz)
    (hLift : √(∑ t, p t * ∑ a, rectSquare ((P t a - E t a) * X)) ≤ 2 * b₀ + 2 * √(2 * dz))
    (hIdeal : √(∑ t, p t * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
        rectSquare (E t (a, b) * W i * (E t (a, c))ᴴ) else 0) ≤
      √(2 * m * α * d) + 20 * √ε) :
    √(∑ t, p t * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (P t (a, b) * W i * (P t (a, c))ᴴ) else 0) ≤
      √(d / 2) + 28 * √ε + 14 * √dz := by
  have h := two_point_compare p hp P E hP hE W hX hl hr
  exact compressed_m3_budget hd hsmall hθ hb
    (h.trans (add_le_add hIdeal (mul_le_mul_of_nonneg_left hLift (by norm_num))))


omit [Fintype H] [Fintype T] [Fintype I] in
/-- Orthogonality of the two slot projections: restricted ideal list mass
equals the square of the one-direction mask. -/
theorem grouped_pair_square_eq_mask {G : Type*} [Fintype G]
    [DecidableEq N] [DecidableEq G] [DecidableEq A]
    (f g : G → A) (Y : Matrix (N × G) (N × G) ℂ) :
    (∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (groupedE g b * groupedE f a * Y * (groupedE g c * groupedE f a)ᴴ) else 0) =
        rectSquare (agreeDisagreeMask (fun j => f j.2) (fun j => g j.2) Y) := by
  classical
  have hi (s : Prop) [Decidable s] (F : N × G → N × G → ℝ) :
      (if s then ∑ j, ∑ i, F i j else 0) = ∑ j, ∑ i, if s then F i j else 0 := by
    by_cases hs : s <;> simp [hs]
  simp only [rectSquare_entries, hi]
  have hswap (F : A → A → A → (N × G) → (N × G) → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ j, ∑ i, F a b c j i) =
        ∑ j, ∑ i, ∑ a, ∑ b, ∑ c, F a b c j i := by
    calc
      _ = ∑ a, ∑ b, ∑ j, ∑ c, ∑ i, F a b c j i := by
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a, ∑ j, ∑ b, ∑ c, ∑ i, F a b c j i := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ c, ∑ i, F a b c j i := sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ i, ∑ c, F a b c j i :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ j, ∑ a, ∑ i, ∑ b, ∑ c, F a b c j i :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [grouped_pair_entry_sum]
  by_cases hf : f i.2 = f j.2 <;> by_cases hg : g i.2 = g j.2 <;>
    simp [agreeDisagreeMask, mismatch, hf, hg]


omit [Fintype H] in
/-- The exact ideal-array premise of `checked_list_m3` follows by
discarding one of the two directed terms in the variation norm. -/
theorem ideal_pair_norm_le_variation {G : Type*} [Fintype G]
    [DecidableEq N] [DecidableEq G] [DecidableEq A]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (V : T → Matrix (N × G) N ℂ)
    (f g : T → G → A) (W : I → Matrix N N ℂ) :
    √(∑ t, p t * ∑ i, ∑ a : A, ∑ b : A, ∑ c : A, if b ≠ c then
      rectSquare (groupedE (N := N) (g t) b * groupedE (N := N) (f t) a * V t * W i *
        (groupedE (N := N) (g t) c * groupedE (N := N) (f t) a * V t)ᴴ) else 0) ≤
      √(∑ t, p t * ∑ i, rectSquare
        (disagreeMask (fun j : N × G => f t j.2) (V t * W i * (V t)ᴴ) -
         disagreeMask (fun j : N × G => g t j.2) (V t * W i * (V t)ᴴ))) := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (hp t)
  have he (a b c : A) :
      groupedE (N := N) (g t) b * groupedE (N := N) (f t) a * V t * W i *
          (groupedE (N := N) (g t) c * groupedE (N := N) (f t) a * V t)ᴴ =
        groupedE (N := N) (g t) b * groupedE (N := N) (f t) a * (V t * W i * (V t)ᴴ) *
          (groupedE (N := N) (g t) c * groupedE (N := N) (f t) a)ᴴ :=
    ideal_pair_sandwich (V t) (groupedE (N := N) (f t) a) (groupedE (N := N) (g t) b)
      (groupedE (N := N) (g t) c) (groupedE (N := N) (f t) a) (W i)
  simp only [he]
  rw [grouped_pair_square_eq_mask]
  exact one_direction_variation_le _ _ _

end Papers.LowTotalDegree.Grid
