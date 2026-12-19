module

public import Papers.LowTotalDegree.BCSHalting.FreshNorm
public import Papers.LowTotalDegree.BCSHalting.JointMoments
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder

variable {N H J I A S Q : Type*} [Fintype N] [Fintype H] [Fintype J]
  [Fintype I] [Fintype A] [Fintype S] [Fintype Q] [DecidableEq N] [DecidableEq H]

open scoped Classical in
noncomputable def freshLossNorm (law : CommonBlockLaw S Q) (table : I → Q → A)
    (P : S → Q → Q → I → A → Matrix H J ℂ) : ℝ :=
  ∑ b, ∑ z, ∑ x, law.joint b z x *
    ∑ i, ∑ a, if a ≠ table i x then rectSquare (P b z x i a) else 0

set_option maxHeartbeats 500000 in
-- The two weighted substitutions share a triple-indexed joint distribution.
theorem fresh_two_leg_norm
    (law : CommonBlockLaw S Q) (table : I → Q → A)
    (U : I → Matrix N J ℂ) (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (V : S → Matrix H N ℂ) (hV : ∀ b, (V b)ᴴ * V b = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ b x a, (E b x a).IsHermitian) (hE₂ : ∀ b x a, E b x a * E b x a = E b x a)
    (hEc : ∀ b x, ∑ a, E b x a = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ b, (law.marginal b x : ℂ) • ((V b)ᴴ * E b x a * V b) =
      (law.point x : ℂ) • M x a) :
    let K := fun x a => CFC.sqrt (M x a)
    √(freshLossNorm law table (fun b z x i a => V b * K x a * (X * K z (table i z) * U i))) ≤
      √(freshLossNorm law table (fun b z x i a => E b x a * (E b z (table i z) * V b * X * U i))) +
        2 * √(2 * blockDefect law.point M X) := by
  dsimp only
  let T := S × Q × Q
  let p (t : T) := law.joint t.1 t.2.1 t.2.2
  let keep (t : T) (i : I) (a : A) := a ≠ table i t.2.2
  let K (x : Q) (a : A) := CFC.sqrt (M x a)
  let W (t : T) (i : I) := X * K t.2.1 (table i t.2.1) * U i
  let P (t : T) (a : A) := V t.1 * K t.2.2 a
  let R (t : T) (a : A) := E t.1 t.2.2 a * V t.1
  let L (t : T) (a : A) := V t.1 * X * K t.2.1 a
  let B (t : T) (a : A) := E t.1 t.2.1 a * V t.1 * X
  have hK (x a) : (K x a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hs (x a) : K x a * K x a = M x a := CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg
  have hW (t : T) : (X * X - ∑ i, W t i * (W t i)ᴴ).PosSemidef := by
    have hc : (∑ a, K t.2.1 a * K t.2.1 a) = 1 := by simp only [hs, (hM t.2.1).2]
    simpa only [W, hX.eq] using
      fresh_gram_feasible U hU (K t.2.1) (hK t.2.1) hc (fun i => table i t.2.1) X
  have hcomp (t : T) : ∑ a, (E t.1 t.2.2 a)ᴴ * E t.1 t.2.2 a = 1 := by
    simp only [(hE _ _ _).eq, hE₂, hEc]
  have hf (F : T → ℝ) :
      ∑ t, p t * F t = ∑ b, ∑ z, ∑ x, law.joint b z x * F (b, z, x) := by
    dsimp only [T, p]
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hleft0 := dilation_error_budget (fun x b => law.marginal b x) law.point law.marginal_point
    law.point_total law.point_nonneg V hV E hE hE₂ M (fun x => (hM x).1)
    (fun x => (hM x).2) havg hX
  have hright0 := fresh_dilation_budget (fun x b => law.marginal b x) law.point law.marginal_point
    law.point_total law.point_nonneg V hV E hE hE₂ M hM havg hX
  have hleft : (∑ t, p t * ∑ a, rectSquare ((P t a - R t a) * X)) ≤
      2 * blockDefect law.point M X := by
    rw [hf]
    simp only [P, R, joint_avg_second]
    rw [sum_comm]
    have hswap (b : S) (x : Q) (a : A) :
        rectSquare ((V b * K x a - E b x a * V b) * X) =
          rectSquare (localDilationError (V b) (E b x a) (K x a) * X) := by
      rw [show V b * K x a - E b x a * V b =
        -localDilationError (V b) (E b x a) (K x a) by simp [localDilationError]]
      simp only [Matrix.neg_mul, rectSquare, Matrix.conjTranspose_neg, Matrix.mul_neg, neg_neg]
    simpa only [hswap] using hleft0
  have hright : (∑ t, p t * ∑ a, rectSquare (L t a - B t a)) ≤ 2 * blockDefect law.point M X := by
    rw [hf]
    simp only [L, B, joint_avg_first]
    rwa [sum_comm] at hright0
  have h₁ := fresh_one_leg_state_replacement p (fun t => law.joint_nonneg ..) W hX hW P R keep
  have h₂ := fresh_grouped_projection_replacement p (fun t => law.joint_nonneg ..) U hU
    (fun t => E t.1 t.2.2) hcomp L B (fun t i => table i t.2.1) keep
  have h₂ := h₂.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hright))
  simp only [P, R, W, keep, L, B, Matrix.mul_assoc] at h₁ h₂
  -- The middle arrays agree by associativity of multiplication.
  have h₁' := h₁.trans (add_le_add h₂ (Real.sqrt_le_sqrt hleft))
  dsimp only [freshLossNorm]
  simp only [Matrix.mul_assoc]
  rw [hf, hf] at h₁'
  rw [add_assoc, ← two_mul] at h₁'
  convert h₁' using 1
  · congr 1
    refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  · congr 2
    refine sum_congr rfl fun b _ => sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl

omit [DecidableEq H] in
theorem rectSquare_isometry_left (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) (D : Matrix N J ℂ) :
    rectSquare (V * D) = rectSquare D := by
  simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

set_option maxHeartbeats 250000 in
-- Match the marginal on the lifted space with the independent point loss.
omit [DecidableEq H] in
open scoped Classical in
theorem fresh_lost_norm
    (law : CommonBlockLaw S Q) (table : I → Q → A)
    (U : I → Matrix N J ℂ) (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (V : S → Matrix H N ℂ) (hV : ∀ b, (V b)ᴴ * V b = 1)
    (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ b x a, (E b x a).IsHermitian)
    (hE₂ : ∀ b x a, E b x a * E b x a = E b x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ b, (law.marginal b x : ℂ) • ((V b)ᴴ * E b x a * V b) =
      (law.point x : ℂ) • M x a) :
    √(∑ z, law.point z * ∑ i, ∑ a,
      if a ≠ table i z then rectSquare (X * CFC.sqrt (M z a) * U i) else 0) ≤
      √(∑ z, ∑ b, law.marginal b z * ∑ i, ∑ a,
        if a ≠ table i z then rectSquare (E b z a * V b * X * U i) else 0) +
        √(2 * blockDefect law.point M X) := by
  let p (t : Q × S) := law.marginal t.2 t.1
  let P (t : Q × S) (a : A) := V t.2 * X * CFC.sqrt (M t.1 a)
  let R (t : Q × S) (a : A) := E t.2 t.1 a * V t.2 * X
  have h := fresh_one_leg_replacement p (fun t => law.marginal_nonneg ..) U hU P R
    (fun t i a => a ≠ table i t.1)
  have ht (z b a i) : rectSquare (P (z, b) a * U i) =
      rectSquare (X * CFC.sqrt (M z a) * U i) := by
    simpa only [P, Matrix.mul_assoc] using
      rectSquare_isometry_left (V b) (hV b) (X * CFC.sqrt (M z a) * U i)
  simp only [Fintype.sum_prod_type, ht, p, ← Finset.sum_mul, law.marginal_point] at h
  simp only [P, R] at h
  exact h.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (fresh_dilation_budget _ _ law.marginal_point law.point_total law.point_nonneg
      V hV E hE hE₂ M hM havg hX)))

end Papers.LowTotalDegree.BCSHalting
