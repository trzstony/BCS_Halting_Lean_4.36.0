module

public import Papers.LowTotalDegree.BCSHalting.RecoveryComparison
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-! The actual uniform point/trace marginals of the comparison masks.
The second x-position is uniform by translation for every fixed y-mask. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryMaskMarginals

open Matrix Finset RecoveryComparison
open scoped BigOperators

variable {F I J : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

abbrev TraceIndex (F : Type) [Zero F] := {r : F // r ≠ 0}

abbrev Masks (F I J : Type) [Zero F] := TraceIndex F × F × (J → F) × (I → F)

variable {T U : Type} [Fintype T] [Fintype U]

/-- The uniform weight can be used in the weighted comparison lemmas. -/
noncomputable def uWeight (_ : T) : ℝ := (Fintype.card T : ℝ)⁻¹

theorem uWeight_nonneg (t : T) : 0 ≤ uWeight t := by
  unfold uWeight
  positivity

theorem uWeight_normalized [Nonempty T] : (∑ t : T, uWeight t) = 1 := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]

theorem avg_eq_expect (f : T → ℝ) : avg uWeight f = 𝔼 t, f t := by
  simp only [avg, uWeight, expect, card_univ, ← mul_sum, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast]

theorem expect_eq_inv_sum (f : T → ℝ) :
    (𝔼 t, f t) = (Fintype.card T : ℝ)⁻¹ * ∑ t, f t := by
  rw [← avg_eq_expect]
  exact (mul_sum _ _ _).symm

theorem expect_product (f : T × U → ℝ) :
    (𝔼 p, f p) = 𝔼 t : T, 𝔼 u : U, f (t, u) := by
  rw [← Finset.expect_product, ← Finset.univ_product_univ]

theorem expect_comm (f : T → U → ℝ) :
    (𝔼 t, 𝔼 u, f t u) = (𝔼 u, 𝔼 t, f t u) := by
  rw [← expect_product (fun p : T × U => f p.1 p.2), ← expect_product (fun p : U × T => f p.2 p.1)]
  exact Fintype.expect_equiv (Equiv.prodComm T U) _ _ fun _ => rfl

/-- View the four independent uniform masks in their sampling order. -/
theorem joint_expect (f : Masks F I J → ℝ) :
    (𝔼 m, f m) = 𝔼 r : TraceIndex F, 𝔼 t : F, 𝔼 s : J → F, 𝔼 h : I → F, f (r, t, s, h) := by
  simp only [Masks, expect_product]

/-- The first x-variable is an independent uniform point and nonzero trace. -/
theorem left₀ (f : (I → F) → F → TraceIndex F → ℝ) :
    (𝔼 m : Masks F I J, f m.2.2.2 m.2.1 m.1) = 𝔼 r, 𝔼 t, 𝔼 h, f h t r := by
  simp only [joint_expect, Fintype.expect_const]

/-- The shifted second x-variable has exactly the same point/trace law.
This uses translation of h for every s, then translation of t. -/
theorem left₁ (L : Matrix J I F) (f : (I → F) → F → TraceIndex F → ℝ) :
    (𝔼 m : Masks F I J, f (m.2.2.2 + Lᵀ *ᵥ m.2.2.1) (m.2.1 + 1) m.1) =
      𝔼 r, 𝔼 t, 𝔼 h, f h t r := by
  have hshift (r : TraceIndex F) (t : F) (s : J → F) :
      (𝔼 h : I → F, f (h + Lᵀ *ᵥ s) (t + 1) r) = 𝔼 h : I → F, f h (t + 1) r :=
    Fintype.expect_equiv (Equiv.addRight (Lᵀ *ᵥ s)) _ _ fun _ => rfl
  have tshift (r : TraceIndex F) :
      (𝔼 t : F, 𝔼 h : I → F, f h (t + 1) r) = 𝔼 t : F, 𝔼 h : I → F, f h t r :=
    Fintype.expect_equiv (Equiv.addRight (1 : F)) _ _ fun _ => rfl
  simp only [joint_expect, hshift, Fintype.expect_const, tshift]

/-- The y-variable is an independent uniform point and nonzero trace. -/
theorem right (f : (J → F) → TraceIndex F → ℝ) :
    (𝔼 m : Masks F I J, f m.2.2.1 m.1) = 𝔼 r, 𝔼 s, f s r := by
  simp only [joint_expect, Fintype.expect_const]

end Papers.LowTotalDegree.BCSHalting.RecoveryMaskMarginals
