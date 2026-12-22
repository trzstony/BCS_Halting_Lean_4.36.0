module

public import Papers.LowTotalDegree.GridSlotSupport
public import Papers.LowTotalDegree.GridM3Bridge
import Mathlib.Tactic

/-! The compressed M3 estimate for an independent full ordered pair.
The variation premise is the actual mask difference. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {Q A N B G : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype B] [Fintype G]

omit [Fintype Q] in
/-- The ideal mask inequality also holds for a dilation whose input is
a possibly smaller support space. -/
theorem grid_support_direction_mask [DecidableEq N] [DecidableEq G] [DecidableEq A]
    (f g : G → A) (V : Matrix (N × G) B ℂ) (W : Matrix B B ℂ) :
    (∑ a, ∑ b, ∑ c, if b ≠ c then
      rectSquare (groupedE (N := N) g b * groupedE (N := N) f a * V * W *
        (groupedE (N := N) g c * groupedE (N := N) f a * V)ᴴ) else 0) ≤
      rectSquare (disagreeMask (fun j : N × G => f j.2) (V * W * Vᴴ) -
        disagreeMask (fun j : N × G => g j.2) (V * W * Vᴴ)) := by
  have he (a b c : A) :
      groupedE (N := N) g b * groupedE (N := N) f a * V * W *
        (groupedE (N := N) g c * groupedE (N := N) f a * V)ᴴ =
      groupedE (N := N) g b * groupedE (N := N) f a * (V * W * Vᴴ) *
        (groupedE (N := N) g c * groupedE (N := N) f a)ᴴ :=
    by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [he, grouped_pair_square_eq_mask]
  exact one_direction_variation_le _ _ _

/-- Supply the full list-wise residual M3 premise using the actual
independent ordered-pair sampler restricted to the common support. -/
theorem grid_ordered_pair_residual_m3 [Nonempty Q]
    [DecidableEq N] [DecidableEq B] [DecidableEq G] [DecidableEq A]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ q, Comparison.IsPOVM (M q))
    (J : Matrix N B ℂ) (hJ : Jᴴ * J = 1)
    (V : (Q × Q) → Matrix (N × G) N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (f g : Q × Q → G → A)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) {Z : Matrix B B ℂ} (hZ : Z.IsHermitian)
    (hcap : (X * X - J * (Z * Z) * Jᴴ).PosSemidef)
    {m α ε θ : ℝ} (hsmall : 64 * m * α ≤ 1) (hθ : θ ≤ 2 * √ε)
    (hpair :
      meanHS (fun t a => localDilationError (V t) (groupedE (f t) a) (M t.1 a) * X) +
      meanHS (fun t a => localDilationError (V t) (groupedE (g t) a) (M t.2 a) * X) ≤ 2 * θ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    let C q a := Jᴴ * M q a * J
    (∀ {L : Type} [Fintype L] (W : L → Matrix B B ℂ),
      (Z * Z - ∑ i, W i * (W i)ᴴ).PosSemidef →
      (Z * Z - ∑ i, (W i)ᴴ * W i).PosSemidef →
      meanHS (fun t i =>
        disagreeMask (fun j : N × G => f t j.2) ((V t * J) * W i * (V t * J)ᴴ) -
        disagreeMask (fun j : N × G => g t j.2) ((V t * J) * W i * (V t * J)ᴴ)) ≤
        √(2 * m * α * (∑ i, blockDefect p C (W i))) + 20 * √ε) →
    GridResidualM3 p C Z ε := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let r (t : Q × Q) := p t.1 * p t.2
  let C q a := Jᴴ * M q a * J
  let K q a := CFC.sqrt (C q a)
  let D t := V t * J
  let E (t : Q × Q) a := groupedE (N := N) (f t) a
  let F (t : Q × Q) a := groupedE (N := N) (g t) a
  let dz := blockDefect p C Z
  dsimp only
  intro hvar L _ W hl hr
  have hC (q : Q) : Comparison.IsPOVM (C q) := by
    refine ⟨fun a => ((hM q).1 a).conjTranspose_mul_mul_same J, ?_⟩
    simp only [C, ← Matrix.sum_mul, ← Matrix.mul_sum, (hM q).2, Matrix.mul_one, hJ]
  have hp : ∑ q, p q = 1 := by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]
  have hp0 (q : Q) : 0 ≤ p q := by positivity
  have hr0 (t : Q × Q) : 0 ≤ r t := mul_nonneg (hp0 t.1) (hp0 t.2)
  have hm1 (u : Q → ℝ) : (𝔼 t : Q × Q, u t.1) = 𝔼 q, u q := by
    simp only [Fintype.expect_prod_type, Fintype.expect_const]
  have hm2 (u : Q → ℝ) : (𝔼 t : Q × Q, u t.2) = 𝔼 q, u q := by
    simp only [Fintype.expect_prod_type, Fintype.expect_const]
  have hpr : (Fintype.card (Q × Q) : ℝ)⁻¹ = (Fintype.card Q : ℝ)⁻¹ * (Fintype.card Q : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, _root_.mul_inv_rev]
  have hD (t : Q × Q) : (D t)ᴴ * D t = 1 := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V t)ᴴ (V t), hV t, Matrix.one_mul, hJ]
  have hK (q : Q) (a : A) : (K q a).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hKs (q : Q) (a : A) : K q a * K q a = C q a :=
    CFC.sqrt_mul_sqrt_self _ ((hC q).1 a).nonneg
  have hKc (q : Q) : ∑ a, K q a * K q a = 1 := by simpa only [hKs] using (hC q).2
  have hFg (t : Q × Q) : ∑ a, (F t a)ᴴ * F t a = 1 := by
    simp only [F, groupedE_adjoint, groupedE_sq, groupedE_complete]
  have hEq (t : Q × Q) : ∑ a, E t a = 1 := groupedE_complete _
  have hFc (t : Q × Q) : ∑ a, F t a = 1 := groupedE_complete _
  have hZ4 (t : Q × Q) : ((4 : ℂ) • (1 : Matrix B B ℂ) -
      ∑ a, (localDilationError (D t) (F t a) (K t.2 a))ᴴ *
        localDilationError (D t) (F t a) (K t.2 a)).PosSemidef := by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using
      dilation_error_uniform (D t) (hD t) (F t) (K t.2)
        (groupedE_adjoint (g t)) (groupedE_sq (g t)) (hFc t) (hK t.2) (hKc t.2)
  have hℓ := grid_uniform_slot_support Prod.fst hm1 M hM J hJ V hV E hX hZ hcap le_rfl
  have hᵣ := grid_uniform_slot_support Prod.snd hm2 M hM J hJ V hV F hX hZ hcap le_rfl
  have hsum :
      √(∑ t, r t * ∑ a, rectSquare (localDilationError (D t) (E t a) (K t.1 a) * Z)) +
      √(∑ t, r t * ∑ a, rectSquare (localDilationError (D t) (F t a) (K t.2 a) * Z)) ≤
        2 * (θ + 2 * √dz) := by
    simp only [meanHS, grid_uniform_expect_sum, hpr] at hℓ hᵣ
    have h := add_le_add hℓ hᵣ
    have hpair' :
        (meanHS fun t a => localDilationError (V t) (E t a) (M t.1 a) * X) +
        (meanHS fun t a => localDilationError (V t) (F t a) (M t.2 a) * X) ≤ 2 * θ := hpair
    simp only [meanHS, grid_uniform_expect_sum, hpr] at hpair'
    dsimp only [D, K, C, p, r, dz] at h ⊢
    linarith only [h, hpair']
  have hcom := block_sqrt_commutator_budget p hp hp0 C (fun q a => (hC q).1 a)
    (fun q => (hC q).2) hZ
  have hcom' :
      (∑ t, r t * ∑ a, rectSquare (K t.1 a * Z - Z * K t.1 a)) ≤ 2 * dz := by
    have heq : (𝔼 t : Q × Q, ∑ a, rectSquare (K t.1 a * Z - Z * K t.1 a)) =
        ∑ t, r t * ∑ a, rectSquare (K t.1 a * Z - Z * K t.1 a) := by
      simp only [grid_uniform_expect_sum, hpr, r, p]
    rw [← heq]
    rw [hm1 (fun q => ∑ a, rectSquare (K q a * Z - Z * K q a)), grid_uniform_expect_sum]
    exact hcom
  let P (t : Q × Q) (ab : A × A) := D t * (K t.2 ab.2 * K t.1 ab.1)
  let R (t : Q × Q) (ab : A × A) := F t ab.2 * E t ab.1 * D t
  have hP t : ∑ a, (P t a)ᴴ * P t a = 1 :=
    original_pair_gram (D t) (hD t) _ _ (hK t.1) (hKc t.1) (hK t.2) (hKc t.2)
  have hR t : ∑ a, (R t a)ᴴ * R t a = 1 :=
    ideal_pair_gram (D t) (hD t) (E t) (F t)
      (groupedE_adjoint (f t)) (groupedE_sq (f t)) (hEq t) (hFg t)
  have hLift := ordered_lift_budget_sum r hr0 D E F (fun t => K t.1) (fun t => K t.2)
    hFg (fun t => hK t.1) (fun t => hKc t.1) hZ4 Z hsum hcom'
  have hIdeal : √(∑ t, r t * ∑ i, ∑ a, ∑ b, ∑ c, if b ≠ c then
        rectSquare (R t (a, b) * W i * (R t (a, c))ᴴ) else 0) ≤
      √(2 * m * α * (∑ i, blockDefect p C (W i))) + 20 * √ε := by
    have h := hvar W hl hr
    simp only [meanHS, grid_uniform_expect_sum, hpr] at h
    refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (hr0 t))) h
    exact grid_support_direction_mask (f t) (g t) (D t) (W i)
  have hd : 0 ≤ ∑ i, blockDefect p C (W i) := sum_nonneg fun i _ =>
    blockDefect_nonneg p hp hp0 C K hK hKs (fun t => (hC t).2) (W i)
  have hpath := checked_list_m3 r hr0 P R hP hR W hZ hl hr hd hsmall hθ
    (le_refl (θ + 2 * √dz)) hLift hIdeal
  have hsand (t : Q × Q) (a b c : A) (i : L) :
      rectSquare (P t (a, b) * W i * (P t (a, c))ᴴ) =
      rectSquare (K t.2 b * K t.1 a * W i * K t.1 a * K t.2 c) := by
    rw [show P t (a, b) = D t * (K t.2 b * K t.1 a) from rfl,
      show P t (a, c) = D t * (K t.2 c * K t.1 a) from rfl, original_kraus_sandwich _ (hD t),
      Matrix.conjTranspose_mul, (hK t.1 a).eq, (hK t.2 c).eq]
    simp only [Matrix.mul_assoc]
  simp only [hsand, Fintype.sum_prod_type, r] at hpath
  rw [Finset.sum_comm] at hpath
  have hdef := defect_masked_pair p hp C K hK hKs (fun q => (hC q).2) W
  rwa [hdef] at hpath

end Papers.LowTotalDegree.Grid
