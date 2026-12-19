module

public import Papers.LowTotalDegree.RevisedTensor.BlockDilation
import Mathlib.Tactic

/-! Defect identities for the original, nonideal lifted arrays. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset

variable {N H I A Q S : Type*} [Fintype N] [Fintype H] [Fintype I] [Fintype A]
  [Fintype Q] [Fintype S] [DecidableEq N] [DecidableEq A]

/-- Defect of the checked list, before its probability is absorbed into columns. -/
noncomputable def checkedListDefect (p : Q → ℝ) (M K : Q → A → Matrix N N ℂ)
    (W : I → Matrix N N ℂ) : ℝ :=
  ∑ x, p x * ∑ i, ∑ a, blockDefect p M (K x a * W i * K x a)

omit [DecidableEq N] [DecidableEq A] in
/-- Move a factor independent of the block index outside its marginal sum. -/
theorem joint_sum_left {U V : Type*} [Fintype U] [Fintype V]
    (p : U → V → ℝ) (g : V → ℝ) :
    (∑ u, ∑ v, p u v * g v) = ∑ v, (∑ u, p u v) * g v := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun v _ => (Finset.sum_mul ..).symm

theorem defect_masked_single (p : Q → ℝ) (hp : ∑ x, p x = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsK : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) :
    (∑ x, p x * ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (K x b * W i * K x c) else 0) = ∑ i, blockDefect p M (W i) := by
  classical
  simp only [blockDefect_off_diagonal p hp M K hK hsK hM, rectSquare, hsSquare]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun b _ => ?_
  rw [← show univ.filter (fun c : A => b ≠ c) = univ.erase b by
    ext c; simp [ne_comm], Finset.sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : b ≠ c <;> simp [h, Matrix.mul_assoc]

omit [Fintype S] in
/-- Expanding a checked list puts its independent first query outside the
second query on which the defect is evaluated. -/
theorem defect_masked_pair (p : Q → ℝ) (hp : ∑ x, p x = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsK : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) :
    (∑ z, ∑ x, (p z * p x) * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (K z b * K x a * W i * K x a * K z c) else 0) =
      checkedListDefect p M K W := by
  rw [Finset.sum_comm]
  unfold checkedListDefect
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_comm (p _) (p x), mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [blockDefect_off_diagonal p hp M K hK hsK hM, rectSquare, hsSquare,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
  rw [← show univ.filter (fun c : A => b ≠ c) = univ.erase b by
    ext c; simp [ne_comm], Finset.sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : b ≠ c <;> simp [h, Matrix.mul_assoc]

omit [Fintype I] [Fintype A] [Fintype Q] [Fintype S] [DecidableEq A] in
/-- Remove a common isometry from an original Kraus sandwich. -/
theorem original_kraus_sandwich (V : Matrix H N ℂ) (hV : Vᴴ * V = 1)
    (R W L : Matrix N N ℂ) :
    rectSquare ((V * L) * W * (V * R)ᴴ) = rectSquare (L * W * Rᴴ) := by
  rw [← rectSquare_isometry V hV (L * W * Rᴴ)]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype I] [Fintype A] [Fintype Q] [Fintype S] [DecidableEq N] [DecidableEq A] in
/-- Pull out the common Naimark lift in a one-point ideal sandwich. -/
theorem ideal_single_sandwich (V : Matrix H N ℂ) (E F : Matrix H H ℂ)
    (hF : F.IsHermitian) (W : Matrix N N ℂ) :
    E * V * W * (F * V)ᴴ = E * (V * W * Vᴴ) * F := by
  simp only [Matrix.conjTranspose_mul, hF.eq, Matrix.mul_assoc]

omit [Fintype I] [Fintype A] [Fintype Q] [Fintype S] [DecidableEq N] [DecidableEq A] in
/-- Pull out the common lift without changing the order of the point projections. -/
theorem ideal_pair_sandwich (V : Matrix H N ℂ) (E F R U : Matrix H H ℂ)
    (W : Matrix N N ℂ) :
    F * E * V * W * (R * U * V)ᴴ = F * E * (V * W * Vᴴ) * (R * U)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Evaluate the one-point original list using the marginal of the actual coupling. -/
theorem original_single_mass (p : Q → ℝ) (hp : ∑ x, p x = 1) (r : S → Q → ℝ)
    (hm : ∀ x, ∑ s, r s x = p x)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsK : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) :
    (∑ s, ∑ x, r s x * ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (V s * K x b * W i * (V s * K x c)ᴴ) else 0) =
      ∑ i, blockDefect p M (W i) := by
  simp only [original_kraus_sandwich _ (hV _), (hK _ _).eq]
  rw [joint_sum_left]
  simp only [hm]
  exact defect_masked_single p hp M K hK hsK hM W

/-- Evaluate the original checked defect using unconditional independence.
No conditional product law inside a block is assumed. -/
theorem original_pair_mass (p : Q → ℝ) (hp : ∑ x, p x = 1) (w : S → Q → Q → ℝ)
    (hm : ∀ z x, ∑ s, w s z x = p z * p x)
    (V : S → Matrix H N ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (M K : Q → A → Matrix N N ℂ) (hK : ∀ x a, (K x a).IsHermitian)
    (hsK : ∀ x a, K x a * K x a = M x a) (hM : ∀ x, ∑ a, M x a = 1)
    (W : I → Matrix N N ℂ) :
    (∑ s, ∑ z, ∑ x, w s z x * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (V s * (K z b * K x a) * W i * (V s * (K z c * K x a))ᴴ) else 0) =
      checkedListDefect p M K W := by
  simp only [original_kraus_sandwich _ (hV _)]
  simp only [Matrix.conjTranspose_mul, (hK _ _).eq]
  let g (z x : Q) := ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
    rectSquare (K z b * K x a * W i * K x a * K z c) else 0
  have he (z x : Q) :
      (∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
        rectSquare ((K z b * K x a) * W i * (K x a * K z c)) else 0) = g z x := by
    simp only [g, Matrix.mul_assoc]
  simp only [he]
  calc
    _ = ∑ zx : Q × Q, (∑ s, w s zx.1 zx.2) * g zx.1 zx.2 := by
      rw [← joint_sum_left (fun s (zx : Q × Q) => w s zx.1 zx.2) (fun zx => g zx.1 zx.2)]
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      simp only [hm, Fintype.sum_prod_type, g]
      exact defect_masked_pair p hp M K hK hsK hM W

/-- Sum out a point while leaving the common block and the other point intact. -/
theorem joint_sum_last (w : S → Q → Q → ℝ) (r : S → Q → ℝ)
    (hm : ∀ s z, ∑ x, w s z x = r s z) (g : S → Q → ℝ) :
    (∑ s, ∑ z, ∑ x, w s z x * g s z) = ∑ s, ∑ z, r s z * g s z := by
  simp only [← Finset.sum_mul, hm]

/-- Marginalize in the opposite direction when an integrand depends on the first point. -/
theorem joint_sum_middle (w : S → Q → Q → ℝ) (r : S → Q → ℝ)
    (hm : ∀ s x, ∑ z, w s z x = r s x) (g : S → Q → ℝ) :
    (∑ s, ∑ z, ∑ x, w s z x * g s x) = ∑ s, ∑ x, r s x * g s x := by
  refine sum_congr rfl fun s _ => ?_
  rw [joint_sum_left]
  simp only [hm]

/-- The comparison of the actual lifted ideal arrays under the unmodified joint law. -/
theorem ideal_lifted_mass {G : Type*} [Fintype G] [DecidableEq G]
    (w : S → Q → Q → ℝ) (r : S → Q → ℝ) (hm : ∀ s z, ∑ x, w s z x = r s z)
    (f : S → Q → G → A) (B : S → G → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hcoll : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then w s z x else 0) ≤ (∑ x, w s z x) / 2) :
    let V := fun s => Dilation.naimarkV (B s)
    let E := fun s x a => groupedE (N := N) (f s x) a
    (∑ s, ∑ z, ∑ x, w s z x * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (E s z b * E s x a * V s * W i * (E s z c * E s x a * V s)ᴴ) else 0) ≤
      (∑ s, ∑ z, r s z * ∑ i, ∑ b, ∑ c, if b ≠ c then
        rectSquare (E s z b * V s * W i * (E s z c * V s)ᴴ) else 0) / 2 := by
  dsimp only
  have hs (s : S) (z : Q) (i : I) (b c : A) :=
    ideal_single_sandwich (Dilation.naimarkV (B s)) (groupedE (f s z) b)
      (groupedE (f s z) c) (groupedE_adjoint (f s z) c) (W i)
  have ht (s : S) (z x : Q) (i : I) (a b c : A) :=
    ideal_pair_sandwich (Dilation.naimarkV (B s)) (groupedE (f s x) a)
      (groupedE (f s z) b) (groupedE (f s z) c) (groupedE (f s x) a) (W i)
  simp only [ht, hs]
  have hu := ideal_naimark_list_collision w f B W hcoll
  dsimp only at hu
  simp only [hm] at hu
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro z _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · rw [div_eq_mul_inv]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    by_cases h : b ≠ c
    · simp [h, div_eq_mul_inv]; ring
    · simp [h]

end Papers.LowTotalDegree.RevisedTensor
