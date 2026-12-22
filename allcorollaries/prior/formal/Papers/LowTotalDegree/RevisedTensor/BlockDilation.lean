module

public import Papers.LowTotalDegree.RevisedTensor.DilationCollision
import Mathlib.Tactic

/-! Reindexing the restricted arrays in the common-block comparison. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {N H I A T : Type*} [Fintype N] [Fintype H] [Fintype I] [Fintype A]
  [Fintype T] [DecidableEq N] [DecidableEq H] [DecidableEq A]

/-- The two copies of the first answer agree; the second answers disagree. -/
def pairMask (I A : Type*) [Fintype I] [Fintype A] [DecidableEq A] :
    Finset (I × ((A × A) × (A × A))) :=
  univ.filter fun u => u.2.1.1 = u.2.2.1 ∧ u.2.1.2 ≠ u.2.2.2

/-- Removing the equality mask leaves just one index at the first point. -/
theorem pairMask_sum (v : I → A × A → A × A → ℝ) :
    (∑ u ∈ pairMask I A, v u.1 u.2.1 u.2.2) =
      ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then v i (a, b) (a, c) else 0 := by
  unfold pairMask
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

/-- For the second point alone the mask is disagreement. -/
def singleMask (I A : Type*) [Fintype I] [Fintype A] [DecidableEq A] :
    Finset (I × (A × A)) :=
  univ.filter fun u => u.2.1 ≠ u.2.2

theorem singleMask_sum (v : I → A → A → ℝ) :
    (∑ u ∈ singleMask I A, v u.1 u.2.1 u.2.2) =
      ∑ i, ∑ b, ∑ c, if b ≠ c then v i b c else 0 := by
  simp only [singleMask, Finset.sum_filter, Fintype.sum_prod_type]

omit [DecidableEq H] in
/-- Generic specialized one-point replacement: the same family is used on both sides. -/
theorem one_point_compare (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (P E : T → A → Matrix H N ℂ)
    (hP : ∀ t, ∑ a, (P t a)ᴴ * P t a = 1)
    (hE : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (E t b * W i * (E t c)ᴴ) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ b, ∑ c, if b ≠ c then
        rectSquare (P t b * W i * (P t c)ᴴ) else 0) +
      2 * √(∑ t, p t * ∑ a, rectSquare ((E t a - P t a) * X)) := by
  let F (t : T) (u : I × (A × A)) := E t u.2.1 * W u.1 * (E t u.2.2)ᴴ
  let G (t : T) (u : I × (A × A)) := P t u.2.1 * W u.1 * (P t u.2.2)ᴴ
  have h := rectSquare_masked_compare p hp (fun _ => singleMask I A) F G
  have hcost := restricted_replacement p hp E P E P (fun _ => singleMask I A)
    W hX hl hr hP hE
  rw [← two_mul] at hcost
  have key := h.trans (add_le_add_right hcost _)
  have hsum (D : T → A → Matrix H N ℂ) (t : T) :
      (∑ u ∈ singleMask I A, rectSquare (D t u.2.1 * W u.1 * (D t u.2.2)ᴴ)) =
        ∑ i, ∑ b, ∑ c, if b ≠ c then rectSquare (D t b * W i * (D t c)ᴴ) else 0 :=
    singleMask_sum (fun i b c => rectSquare (D t b * W i * (D t c)ᴴ))
  simpa only [F, G, hsum] using key

omit [DecidableEq H] in
/-- The restricted two-point comparison, with the reverse orientation from the one-point bound. -/
theorem two_point_compare (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (P E : T → A × A → Matrix H N ℂ)
    (hP : ∀ t, ∑ a, (P t a)ᴴ * P t a = 1)
    (hE : ∀ t, ∑ a, (E t a)ᴴ * E t a = 1)
    (W : I → Matrix N N ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    √(∑ t, p t * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (P t (a, b) * W i * (P t (a, c))ᴴ) else 0) ≤
      √(∑ t, p t * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
        rectSquare (E t (a, b) * W i * (E t (a, c))ᴴ) else 0) +
      2 * √(∑ t, p t * ∑ a, rectSquare ((P t a - E t a) * X)) := by
  let F (t : T) (u : I × ((A × A) × (A × A))) := P t u.2.1 * W u.1 * (P t u.2.2)ᴴ
  let G (t : T) (u : I × ((A × A) × (A × A))) := E t u.2.1 * W u.1 * (E t u.2.2)ᴴ
  have h := rectSquare_masked_compare p hp (fun _ => pairMask I A) F G
  have hcost := restricted_replacement p hp P E P E (fun _ => pairMask I A)
    W hX hl hr hE hP
  rw [← two_mul] at hcost
  have key := h.trans (add_le_add_right hcost _)
  have hsum (D : T → A × A → Matrix H N ℂ) (t : T) :
      (∑ u ∈ pairMask I A, rectSquare (D t u.2.1 * W u.1 * (D t u.2.2)ᴴ)) =
        ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then rectSquare (D t (a, b) * W i * (D t (a, c))ᴴ) else 0 :=
    pairMask_sum (fun i b c => rectSquare (D t b * W i * (D t c)ᴴ))
  simpa only [F, G, hsum] using key

omit [Fintype N] [Fintype I] [Fintype T] [DecidableEq A] in
/-- Complete grouped projections composed with the block isometry. -/
theorem projected_lift_gram (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E : A → Matrix H H ℂ) (hE : ∀ a, (E a).IsHermitian)
    (hs : ∀ a, E a * E a = E a) (hc : ∑ a, E a = 1) :
    (∑ a, (E a * V)ᴴ * (E a * V)) = 1 := by
  calc
    _ = ∑ a, Vᴴ * (E a * E a) * V := by
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_mul, (hE a).eq]
      simp only [Matrix.mul_assoc]
    _ = Vᴴ * (∑ a, E a) * V := by simp only [hs, Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by rw [hc, Matrix.mul_one, hV]

omit [Fintype I] [Fintype T] [DecidableEq A] [DecidableEq H] in
/-- Original square root Kraus maps composed with the same isometry. -/
theorem kraus_lift_gram (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (K : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hc : ∑ a, K a * K a = 1) :
    (∑ a, (V * K a)ᴴ * (V * K a)) = 1 := by
  convert hc using 1
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc ((K a)ᴴ), hV,
    Matrix.mul_one, (hK a).eq]

omit [Fintype I] [Fintype T] [Fintype A] [DecidableEq A] [DecidableEq N] [DecidableEq H] in
theorem rectSquare_neg (Y : Matrix H N ℂ) : rectSquare (-Y) = rectSquare Y := by
  simp only [rectSquare, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

omit [Fintype I] [DecidableEq A] in
/-- The full ordered-pair error budget in (M3), with the actual square-root
operator order and the same coupled sampling law in all three terms. -/
theorem pair_lift_cost
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (V : T → Matrix H N ℂ) (E F : T → A → Matrix H H ℂ)
    (K L : T → A → Matrix N N ℂ)
    (hF : ∀ t, ∑ b, (F t b)ᴴ * F t b = 1)
    (hK : ∀ t a, (K t a).IsHermitian) (hsK : ∀ t, ∑ a, K t a * K t a = 1)
    (hZ : ∀ t, ((4 : ℂ) • (1 : Matrix N N ℂ) -
      ∑ b, (localDilationError (V t) (F t b) (L t b))ᴴ *
        localDilationError (V t) (F t b) (L t b)).PosSemidef)
    (X : Matrix N N ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h₁ : (∑ t, p t * ∑ a, rectSquare (localDilationError (V t) (E t a) (K t a) * X)) ≤
      2 * r ^ 2)
    (h₂ : (∑ t, p t * ∑ b, rectSquare (localDilationError (V t) (F t b) (L t b) * X)) ≤
      2 * r ^ 2)
    (h₃ : (∑ t, p t * ∑ a, rectSquare (K t a * X - X * K t a)) ≤ 2 * r ^ 2) :
    √(∑ t, p t * ∑ ab : A × A, rectSquare
      ((V t * (L t ab.2 * K t ab.1) - F t ab.2 * E t ab.1 * V t) * X)) ≤
      4 * √2 * r := by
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
  have h4 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 4))
  apply ((add_le_add (add_le_add (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)) h4)).trans
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr]
  norm_num
  ring_nf
  exact le_rfl

omit [Fintype N] [Fintype I] [Fintype T] [DecidableEq A] in
/-- Gram completeness for ordered ideal lifts indexed by (first answer, second answer). -/
theorem ideal_pair_gram (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (E F : A → Matrix H H ℂ) (hE : ∀ a, (E a).IsHermitian)
    (hs : ∀ a, E a * E a = E a) (hc : ∑ a, E a = 1)
    (hF : ∑ b, (F b)ᴴ * F b = 1) :
    (∑ ab : A × A, (F ab.2 * E ab.1 * V)ᴴ * (F ab.2 * E ab.1 * V)) = 1 := by
  have h := composed_gram_complete F (fun a => E a * V) hF (projected_lift_gram V hV E hE hs hc)
  simp only [Fintype.sum_prod_type, Matrix.mul_assoc] at h ⊢
  rwa [Finset.sum_comm]

omit [Fintype I] [Fintype T] [DecidableEq A] [DecidableEq H] in
/-- Gram completeness for ordered original lifts with the same index order. -/
theorem original_pair_gram (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (K L : A → Matrix N N ℂ) (hK : ∀ a, (K a).IsHermitian)
    (hsK : ∑ a, K a * K a = 1) (hL : ∀ a, (L a).IsHermitian)
    (hsL : ∑ a, L a * L a = 1) :
    (∑ ab : A × A, (V * (L ab.2 * K ab.1))ᴴ * (V * (L ab.2 * K ab.1))) = 1 := by
  have hc : (∑ a, (K a)ᴴ * K a) = 1 := by simpa only [(hK _).eq] using hsK
  have h := composed_gram_complete (fun b => V * L b) K (kraus_lift_gram V hV L hL hsL) hc
  simp only [Fintype.sum_prod_type, Matrix.mul_assoc] at h ⊢
  rwa [Finset.sum_comm]

end Papers.LowTotalDegree.RevisedTensor
