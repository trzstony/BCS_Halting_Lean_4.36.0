import CornerDetectingComparison

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Frobenius

namespace HaltingLCS.DetectingSupport

open Matrix
open Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
open Papers.LowTotalDegree.BCSHalting.HaltingLCSCornerBoundary

noncomputable section

variable {n : Type} {V Ω : Type*} [Fintype n] [DecidableEq n]
  [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] [Fintype Ω] [Nonempty Ω]

set_option maxHeartbeats 1200000 in
/-- On a corner the approximate product of two additive families remains
approximately additive, at the cost of one cross-commutation and three
right-boundary terms. This is the multiplication transport input. -/
theorem pointwise_product_defect (e : Matrix n n ℂ) (he : e ≠ 0)
    (Xsum X₀ X₁ Ysum Y₀ Y₁ : U n) :
    atCorner e (((Xsum * Ysum : U n) : Matrix n n ℂ) -
      ((X₀ * Y₀ * (X₁ * Y₁) : U n) : Matrix n n ℂ)) ‖e‖ ≤
      atCorner e ((Xsum : Matrix n n ℂ) - ((X₀ * X₁ : U n) : Matrix n n ℂ)) ‖e‖ +
      atCorner e ((Ysum : Matrix n n ℂ) - ((Y₀ * Y₁ : U n) : Matrix n n ℂ)) ‖e‖ +
      atCorner e (((X₁ * Y₀ : U n) : Matrix n n ℂ) -
        ((Y₀ * X₁ : U n) : Matrix n n ℂ)) ‖e‖ +
      2 * boundary e ‖e‖ Y₀ + 4 * boundary e ‖e‖ Y₁ := by
  let r := ‖e‖
  have hr : 0 < r := norm_pos_iff.mpr he
  let DX : Matrix n n ℂ := (Xsum : Matrix n n ℂ) - ((X₀ * X₁ : U n) : Matrix n n ℂ)
  let DY : Matrix n n ℂ := (Ysum : Matrix n n ℂ) - ((Y₀ * Y₁ : U n) : Matrix n n ℂ)
  let DC : Matrix n n ℂ := ((X₁ * Y₀ : U n) : Matrix n n ℂ) -
    ((Y₀ * X₁ : U n) : Matrix n n ℂ)
  let A : Matrix n n ℂ := (Xsum : Matrix n n ℂ) * DY
  let B : Matrix n n ℂ := DX * ((Y₀ * Y₁ : U n) : Matrix n n ℂ)
  let C : Matrix n n ℂ := (X₀ : Matrix n n ℂ) * (DC * (Y₁ : Matrix n n ℂ))
  have hh : ((Xsum * Ysum : U n) : Matrix n n ℂ) -
      ((X₀ * Y₀ * (X₁ * Y₁) : U n) : Matrix n n ℂ) = (A + B) + C := by
    simp only [A, B, C, DX, DY, DC, Submonoid.coe_mul, Matrix.mul_sub, Matrix.sub_mul, mul_assoc]
    abel
  rw [hh]
  have h₀ := atCorner_add_le e (A+B) C hr
  have h₁ := atCorner_add_le e A B hr
  have hA : atCorner e A r = atCorner e DY r := atCorner_left_unitary e DY r Xsum
  have hB := (abs_le.mp (right_corner_change e DX hr (Y₀ * Y₁) 2
    (diff_unitaries_left Xsum (X₀ * X₁)))).2
  have hC := (abs_le.mp (right_corner_change e DC hr Y₁ 2
    (diff_unitaries_left (X₁ * Y₀) (Y₀ * X₁)))).2
  have hb' : atCorner e B r - atCorner e DX r ≤ 2 * boundary e r (Y₀ * Y₁) := hB
  have hc : atCorner e C r = atCorner e (DC * (Y₁ : Matrix n n ℂ)) r :=
    atCorner_left_unitary e _ r X₀
  rw [← hc] at hC
  have hb := boundary_mul e hr Y₀ Y₁
  calc
    atCorner e ((A + B) + C) r ≤
        atCorner e DX r + atCorner e DY r + atCorner e DC r +
          2 * boundary e r Y₀ + 4 * boundary e r Y₁ := by
      linarith only [h₀, h₁, hA, hb', hC, hb]
    _ = _ := rfl

/-- The two multiplication comparisons have exactly the same test residual
after multiplying on the appropriate side; moving the right factor off
the corner contributes the stated boundary cost. -/
theorem multiplication_comparison_left (e : Matrix n n ℂ) (he : e ≠ 0) (X Y Z : U n) :
    |atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) ‖e‖ -
      atCorner e (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - ((Z * Y : U n) : Matrix n n ℂ)) ‖e‖| ≤
      2 * boundary e ‖e‖ X := by
  have hs : (((X * Y * X⁻¹ : U n) : Matrix n n ℂ) - ((Z * Y : U n) : Matrix n n ℂ)) *
      (X : Matrix n n ℂ) = (((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) := by
    have h : (X * Y * X⁻¹) * X = X * Y := by group
    rw [Matrix.sub_mul, ← Submonoid.coe_mul, ← Submonoid.coe_mul, h]
  have h := right_corner_change e _ (norm_pos_iff.mpr he) X 2
    (diff_unitaries_left (X * Y * X⁻¹) (Z * Y))
  rwa [hs] at h

theorem multiplication_comparison_right (e : Matrix n n ℂ) (he : e ≠ 0) (X Y Z : U n) :
    |atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) ‖e‖ -
      atCorner e (((Y * X * Y⁻¹ : U n) : Matrix n n ℂ) - ((Z⁻¹ * X : U n) : Matrix n n ℂ)) ‖e‖| ≤
      2 * boundary e ‖e‖ Y := by
  let D : Matrix n n ℂ := ((Y * X * Y⁻¹ : U n) : Matrix n n ℂ) -
    ((Z⁻¹ * X : U n) : Matrix n n ℂ)
  have gh₁ : Z * ((Y * X * Y⁻¹) * Y) = Z * Y * X := by group
  have gh₂ : Z * ((Z⁻¹ * X) * Y) = X * Y := by group
  have hEq : (Z : Matrix n n ℂ) * (D * (Y : Matrix n n ℂ)) =
      -(((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) := by
    unfold D
    rw [Matrix.sub_mul, Matrix.mul_sub, neg_sub, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
      ← Submonoid.coe_mul, ← Submonoid.coe_mul, gh₁, gh₂]
  have heq : atCorner e (D * (Y : Matrix n n ℂ)) ‖e‖ =
      atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Z * Y * X : U n) : Matrix n n ℂ)) ‖e‖ := by
    rw [← atCorner_left_unitary e _ _ Z, hEq, atCorner_neg]
  have h := right_corner_change e D (norm_pos_iff.mpr he) Y 2
    (diff_unitaries_left (Y*X*Y⁻¹) (Z⁻¹*X))
  rwa [heq] at h

set_option maxHeartbeats 1500000 in
/-- A common unitary residual, compared with two additive families up
to a pointwise boundary error, obeys the same detecting-support bound. -/
theorem transport_comparison {d : ℕ} (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (S T L R : V → U n) (α β κ : ℝ)
    (hT : ∀ a, boundary e ‖e‖ (T a) ≤ α)
    (hSm : ∀ x a, atCorner e ((S (x + a) : Matrix n n ℂ) -
      ((S x * S a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hTm : ∀ x a, atCorner e ((T (x + a) : Matrix n n ℂ) -
      ((T x * T a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hcomp : ∀ a, |atCorner e ((L a : Matrix n n ℂ) - R a) ‖e‖ -
      atCorner e ((S a : Matrix n n ℂ) - T a) ‖e‖| ≤ κ)
    (a : V) :
    atCorner e ((L a : Matrix n n ℂ) - R a) ‖e‖ ^ 2 ≤
      p⁻¹ * (𝔼 z : Ω, atCorner e ((L (s z) : Matrix n n ℂ) - R (s z)) ‖e‖ ^ 2) +
        (1 + p⁻¹) * (8 * β + 40 * α + 4 * κ) := by
  let D (a : V) := atCorner e ((L a : Matrix n n ℂ) - R a) ‖e‖
  let C (a : V) := atCorner e ((S a : Matrix n n ℂ) - T a) ‖e‖
  have hd (a : V) : |D a ^ 2 - C a ^ 2| ≤ 4 * κ := by
    have ha : D a ≤ 2 := corner_diff_le_two e he _ _
    have hb : C a ≤ 2 := corner_diff_le_two e he _ _
    have hpos : 0 ≤ D a + C a := by dsimp [D, C, atCorner]; positivity
    rw [show D a ^ 2 - C a ^ 2 = (D a - C a) * (D a + C a) by ring, abs_mul,
      abs_of_nonneg hpos, mul_comm 4]
    exact mul_le_mul (hcomp a) (by linarith only [ha, hb]) hpos
      ((abs_nonneg _).trans (hcomp a))
  have hav : (𝔼 z : Ω, C (s z) ^ 2) ≤ (𝔼 z : Ω, D (s z) ^ 2) + 4 * κ := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset Ω)) Finset.univ_nonempty (4 * κ),
      ← Finset.expect_add_distrib]
    simp only [Finset.expect, NNRat.smul_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by
      linarith only [(abs_le.mp (hd (s z))).1]) (by positivity)
  have hu : C a ^ 2 ≤ p⁻¹ * (𝔼 z : Ω, C (s z) ^ 2) +
      (1 + p⁻¹) * (4 * (2 * β + 10 * α)) :=
    corner_uniformity basis s p hp hdet e he S T α β hT hSm hTm a
  change D a ^ 2 ≤ p⁻¹ * (𝔼 z : Ω, D (s z) ^ 2) + _
  nlinarith only [(abs_le.mp (hd a)).2, hu, mul_le_mul_of_nonneg_left hav (inv_nonneg.mpr hp.le)]

theorem inverse_additivity {W : Type*} [AddCommGroup W] (e : Matrix n n ℂ) (he : e ≠ 0) (Y : W → U n)
    (α β : ℝ) (hY : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hYm : ∀ x a, atCorner e ((Y (x + a) : Matrix n n ℂ) -
      ((Y x * Y a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β) (x a : W) :
    atCorner e ((((Y (x + a))⁻¹ : U n) : Matrix n n ℂ) -
      (((Y x)⁻¹ * (Y a)⁻¹ : U n) : Matrix n n ℂ)) ‖e‖ ≤ β + 4 * α := by
  have hi := inverse_corner_le e (norm_pos_iff.mpr he) (Y (a + x)) (Y a * Y x)
  rw [_root_.mul_inv_rev, add_comm a x] at hi
  have hb := boundary_mul e (norm_pos_iff.mpr he) (Y a) (Y x)
  have hs := hYm a x
  rw [add_comm a x] at hs
  linarith only [hi, hs, hb, hY a, hY x]

theorem inverse_commutation (e : Matrix n n ℂ) (he : e ≠ 0) (X Y : U n) :
    atCorner e (((X⁻¹ * Y : U n) : Matrix n n ℂ) - ((Y * X⁻¹ : U n) : Matrix n n ℂ)) ‖e‖ ≤
      atCorner e (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖ +
        2 * boundary e ‖e‖ X := by
  let D : Matrix n n ℂ := ((Y * X : U n) : Matrix n n ℂ) - ((X * Y : U n) : Matrix n n ℂ)
  have hu : X⁻¹ * ((Y * X) * X⁻¹) = X⁻¹ * Y := by group
  have hv : X⁻¹ * ((X * Y) * X⁻¹) = Y * X⁻¹ := by group
  have heq : ((X⁻¹ : U n) : Matrix n n ℂ) * (D * ((X⁻¹ : U n) : Matrix n n ℂ)) =
      (((X⁻¹ * Y : U n) : Matrix n n ℂ) - ((Y * X⁻¹ : U n) : Matrix n n ℂ)) := by
    unfold D
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
      ← Submonoid.coe_mul, ← Submonoid.coe_mul, hu, hv]
  rw [← heq, atCorner_left_unitary]
  have h := right_corner_change e D (norm_pos_iff.mpr he) X⁻¹ 2
    (diff_unitaries_left (Y*X) (X*Y))
  rw [boundary_inv] at h
  have hd : atCorner e D ‖e‖ = atCorner e
      (((X * Y : U n) : Matrix n n ℂ) - ((Y * X : U n) : Matrix n n ℂ)) ‖e‖ := by
    unfold D
    rw [← atCorner_neg e (((X * Y : U n) : Matrix n n ℂ) -
      ((Y * X : U n) : Matrix n n ℂ)), neg_sub]
  rw [hd] at h
  linarith only [(abs_le.mp h).2]

set_option maxHeartbeats 2000000 in
/-- Binary bilinear multiplication on the finite coefficient spaces,
upgraded from its detecting test mean once compatible commutation is
uniform. No representation of the entire free algebra is assumed. -/
theorem multiplication_two_variables {d : ℕ} {W : Type*} [AddCommGroup W]
    (basis : Module.Basis (Fin d) (ZMod 2) V)
    (s : Ω → V) (p : ℝ) (hp : 0 < p) (hdet : Detecting p s)
    (e : Matrix n n ℂ) (he : e ≠ 0) (X Y : V → U n) (Z : W → U n)
    (m : V → V → W)
    (hm₁ : ∀ x a b, m (x+a) b = m x b + m a b)
    (hm₂ : ∀ a x b, m a (x+b) = m a x + m a b)
    (α β γ : ℝ)
    (hX : ∀ a, boundary e ‖e‖ (X a) ≤ α)
    (hY : ∀ a, boundary e ‖e‖ (Y a) ≤ α)
    (hZ : ∀ a, boundary e ‖e‖ (Z a) ≤ α)
    (hXm : ∀ x a, atCorner e ((X (x+a) : Matrix n n ℂ) -
      ((X x * X a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hYm : ∀ x a, atCorner e ((Y (x+a) : Matrix n n ℂ) -
      ((Y x * Y a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hZm : ∀ x a, atCorner e ((Z (x+a) : Matrix n n ℂ) -
      ((Z x * Z a : U n) : Matrix n n ℂ)) ‖e‖ ≤ β)
    (hXZ : ∀ a b, atCorner e (((Z a * X b : U n) : Matrix n n ℂ) -
      ((X b * Z a : U n) : Matrix n n ℂ)) ‖e‖ ≤ γ)
    (hYZ : ∀ a b, atCorner e (((Z a * Y b : U n) : Matrix n n ℂ) -
      ((Y b * Z a : U n) : Matrix n n ℂ)) ‖e‖ ≤ γ)
    (a b : V) :
    let D (a b : V) := atCorner e (((X a * Y b : U n) : Matrix n n ℂ) -
        ((Z (m a b) * Y b * X a : U n) : Matrix n n ℂ)) ‖e‖ ^ 2
    D a b ≤ p⁻¹ ^ 2 * (𝔼 z : Ω, 𝔼 w : Ω, D (s z) (s w)) +
      (1 + p⁻¹) ^ 2 * (16 * β + 8 * γ + 184 * α) := by
  let B := 2 * β + γ + 12 * α
  let E := (1 + p⁻¹) * (8 * B + 40 * (2 * α) + 4 * (2 * α))
  let D (a b : V) := atCorner e (((X a * Y b : U n) : Matrix n n ℂ) -
      ((Z (m a b) * Y b * X a : U n) : Matrix n n ℂ)) ‖e‖ ^ 2
  have hr := norm_pos_iff.mpr he
  have ha : 0 ≤ α := (boundary_nonneg e (norm_nonneg e) (X a)).trans (hX a)
  have hb : 0 ≤ β := (by unfold atCorner; positivity : 0 ≤
    atCorner e ((X (a+a) : Matrix n n ℂ) - ((X a * X a : U n) : Matrix n n ℂ)) ‖e‖).trans (hXm a a)
  have hg : 0 ≤ γ := (by unfold atCorner; positivity : 0 ≤
    atCorner e (((Z (m a b) * X a : U n) : Matrix n n ℂ) -
      ((X a * Z (m a b) : U n) : Matrix n n ℂ)) ‖e‖).trans (hXZ (m a b) a)
  have h₁ (a b : V) : D a b ≤ p⁻¹ * (𝔼 w : Ω, D a (s w)) + E := by
    apply transport_comparison basis s p hp hdet e he
      (fun w => X a * Y w * (X a)⁻¹) (fun w => Z (m a w) * Y w)
      (fun w => X a * Y w) (fun w => Z (m a w) * Y w * X a)
    · intro w
      exact (boundary_mul e hr _ _).trans (by linarith only [hZ (m a w), hY w])
    · intro x w
      exact (conjugated_additivity e he _ _ _ _).trans
        (by unfold B; linarith only [hYm x w, hX a, ha, hb, hg])
    · intro x w
      apply (pointwise_product_defect e he _ _ _ _ _ _).trans
      unfold B
      rw [hm₂]
      linarith only [hZm (m a x) (m a w), hYm x w, hYZ (m a w) x, hY x, hY w, ha]
    · intro w
      exact (multiplication_comparison_left e he _ _ _).trans
        (mul_le_mul_of_nonneg_left (hX a) (by norm_num))
  have h₂ (a b : V) : D a b ≤ p⁻¹ * (𝔼 z : Ω, D (s z) b) + E := by
    apply transport_comparison basis s p hp hdet e he
      (fun z => Y b * X z * (Y b)⁻¹) (fun z => (Z (m z b))⁻¹ * X z)
      (fun z => X z * Y b) (fun z => Z (m z b) * Y b * X z)
    · intro z
      have h := boundary_mul e hr (Z (m z b))⁻¹ (X z)
      rw [boundary_inv] at h
      exact h.trans (by linarith only [hZ (m z b), hX z])
    · intro x z
      exact (conjugated_additivity e he _ _ _ _).trans
        (by unfold B; linarith only [hXm x z, hY b, ha, hb, hg])
    · intro x z
      apply (pointwise_product_defect e he _ _ _ _ _ _).trans
      unfold B
      have hi := inverse_additivity e he Z α β hZ hZm (m x b) (m z b)
      have hc := inverse_commutation e he (Z (m z b)) (X x)
      rw [hm₁]
      linarith only [hi, hc, hXm x z, hXZ (m z b) x, hZ (m z b), hX x, hX z]
    · intro z
      exact (multiplication_comparison_right e he _ _ _).trans
        (mul_le_mul_of_nonneg_left (hY b) (by norm_num))
  change D a b ≤ p⁻¹ ^ 2 * (𝔼 z : Ω, 𝔼 w : Ω, D (s z) (s w)) +
    (1 + p⁻¹) ^ 2 * (16 * β + 8 * γ + 184 * α)
  have h := two_variable_uniformity s s D p⁻¹ p⁻¹ E E (inv_nonneg.mpr hp.le) h₂ h₁ a b
  rw [Finset.expect_const Finset.univ_nonempty] at h
  refine h.trans_eq ?_
  unfold E B
  ring

end

end HaltingLCS.DetectingSupport
