module

public import Papers.LowTotalDegree.GridVariation
public import Papers.LowTotalDegree.GridAxisMaskBound
import Mathlib.Tactic

/-! The typed axis and pair mask adapter for the two experiments in
(grid:variation). All remaining one-point costs are treated as scalar budgets. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset Function RevisedTensor
open scoped BigOperators ComplexOrder MatrixOrder

variable {A : Type*} [Fintype A] [Nonempty A] {m : ℕ}

abbrev AxisSingle (m : ℕ) (A : Type*) := Fin m × Point m A

/-- Forgetting the independent resampled position, or treating it as the
designated point, gives the same law on the axis and position. -/
theorem axis_second_expect (base : A) (F : Fin m → Point m A → Point m A → ℝ) :
    (𝔼 t : AxisDraw m A, F t.1 (axisKey base t.1 t.2.1) (update t.2.1 t.1 t.2.2)) =
      𝔼 s : AxisSingle m A, F s.1 (axisKey base s.1 s.2) s.2 := by
  simp only [Fintype.expect_prod_type]
  refine expect_congr rfl fun i _ => ?_
  rw [← Fintype.expect_expect_update (fun x => F i (axisKey base i x) x) i]
  simp only [axisKey, update_idem]

variable {T I H J N S : Type*} [Fintype T] [Fintype I] [Fintype H] [Fintype J]
  [Fintype N] [Fintype S]

omit [Fintype I] [Fintype H] [Fintype J] [Fintype N] [Fintype S] in
private theorem uniform_expect (F : T → ℝ) :
    (𝔼 t, F t) = ∑ t, (Fintype.card T : ℝ)⁻¹ * F t := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

omit [Fintype I] in
theorem residual_mask_mean_le [DecidableEq N]
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1) (label : T → H → S)
    (M : T → S → Matrix N N ℂ) (hM : ∀ t a, (M t a).IsHermitian)
    (hSq : ∀ t, (1 - ∑ a, M t a * M t a).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (W : J → Matrix N N ℂ)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef) :
    meanHS (fun t i => V t * pointResidual (M t) (W i) * (V t)ᴴ -
      disagreeMask (label t) (V t * W i * (V t)ᴴ)) ≤
      2 * meanHS (fun t a =>
        localDilationError (V t) (symbolProjector (label t) a) (M t a) * X) := by
  simp only [meanHS, uniform_expect]
  exact residual_mask_replacement _ (fun _ => by positivity) V hV label M hM hSq W hX hl hr

omit [Fintype T] in
/-- With actual symbol masks and degree-independent axis labels, the
conclusion of (grid:variation) follows from the one-point budgets and the
usual off-diagonal expression for the original Kraus defect. No assumption
that the pair question is a legal axis is made. -/
theorem grid_lift_variation [DecidableEq N] [DecidableEq S]
    (hm : 0 < m) (base : A) {C : Set (A → S)}
    (VA : Fin m → Point m A → Matrix H N ℂ) (hVA : ∀ i q, (VA i q)ᴴ * VA i q = 1)
    (word : Fin m → Point m A → H → A → S) (hword : ∀ i q j, word i q j ∈ C)
    (VP : OrderedPoints m A → Matrix J N ℂ) (hVP : ∀ t, (VP t)ᴴ * VP t = 1)
    (PL PR : OrderedPoints m A → J → S)
    (M K : Point m A → S → Matrix N N ℂ)
    (hM : ∀ x a, (M x a).IsHermitian) (hSq : ∀ x, (1 - ∑ a, M x a * M x a).PosSemidef)
    (hK : ∀ x a, (K x a).IsHermitian) (hKsum : ∀ x, ∑ a, K x a * K x a = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (W : I → Matrix N N ℂ)
    (hl : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef)
    (hr : (X * X - ∑ i, (W i)ᴴ * W i).PosSemidef)
    {α d e ε θ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g)
    (henergy : (m : ℝ) * e ≤ 2 * ε) (hθ : θ ≤ 2 * √ε) :
    let k := fun (t : AxisSingle m A) => axisKey base t.1 t.2
    let va := fun (t : AxisSingle m A) => VA t.1 (k t)
    let lab := fun (t : AxisSingle m A) j => word t.1 (k t) j (t.2 t.1)
    (𝔼 t : AxisSingle m A, ∑ i, ∑ b, ∑ c, if b ≠ c then
      rectSquare (K t.2 b * W i * K t.2 c) else 0) ≤ d →
    meanHS (fun (t : AxisSingle m A) a =>
      localDilationError (va t) (symbolProjector (lab t) a) (K t.2 a) * X) ≤ √(2 * e) →
    meanHS (fun (t : AxisSingle m A) a =>
      localDilationError (va t) (symbolProjector (lab t) a) (M t.2 a) * X) ≤ √e →
    meanHS (fun t a => localDilationError (VP t) (symbolProjector (PL t) a) (M t.1 a) * X) +
      meanHS (fun t a =>
        localDilationError (VP t) (symbolProjector (PR t) a) (M t.2 a) * X) ≤ 2 * θ →
    meanHS (fun t i => disagreeMask (PL t) (VP t * W i * (VP t)ᴴ) -
      disagreeMask (PR t) (VP t * W i * (VP t)ᴴ)) ≤ √(2 * (m : ℝ) * α * d) + 20 * √ε := by
  classical
  dsimp only
  intro hd hAK hAM hPair
  let v x i := pointResidual (M x) (W i)
  let va (t : AxisSingle m A) := VA t.1 (axisKey base t.1 t.2)
  let lab (t : AxisSingle m A) (a : H) := word t.1 (axisKey base t.1 t.2) a (t.2 t.1)
  let vv (t : AxisDraw m A) := va (t.1, t.2.1)
  let al (t : AxisDraw m A) i := disagreeMask (lab (t.1, t.2.1)) (vv t * W i * (vv t)ᴴ)
  let ar (t : AxisDraw m A) i :=
    disagreeMask (fun a => word t.1 (axisKey base t.1 t.2.1) a t.2.2) (vv t * W i * (vv t)ᴴ)
  let pl t i := disagreeMask (PL t) (VP t * W i * (VP t)ᴴ)
  let pr t i := disagreeMask (PR t) (VP t * W i * (VP t)ᴴ)
  have hAL := residual_mask_mean_le va (fun _ => hVA _ _) lab (fun t => M t.2)
    (fun _ => hM _) (fun _ => hSq _) hX W hl hr
  have hAL' : meanHS (fun t i => vv t * v t.2.1 i * (vv t)ᴴ - al t i) ≤ 2 * √e := by
    simpa only [meanHS, Fintype.expect_prod_type, Fintype.expect_const, vv, al, v]
      using hAL.trans (mul_le_mul_of_nonneg_left hAM (by norm_num))
  have hAR' : meanHS (fun t i => vv t * v (update t.2.1 t.1 t.2.2) i * (vv t)ᴴ - ar t i) ≤
      2 * √e := by
    have heq := axis_second_expect base
      (fun i q x => ∑ w, rectSquare
        (VA i q * v x w * (VA i q)ᴴ - disagreeMask (fun a => word i q a (x i))
          (VA i q * W w * (VA i q)ᴴ)))
    simp only [Function.update_self] at heq
    change √(𝔼 t : AxisDraw m A, ∑ i, rectSquare
      (vv t * v (update t.2.1 t.1 t.2.2) i * (vv t)ᴴ - ar t i)) ≤ _
    rw [heq]
    exact hAL.trans (mul_le_mul_of_nonneg_left hAM (by norm_num))
  have hAMask : meanHS (fun t i => disagreeMask (lab t) (va t * W i * (va t)ᴴ)) ≤
      √d + 2 * √(2 * e) := by
    have h := axis_disagree_mask_bound (fun _ : AxisSingle m A =>
      (Fintype.card (AxisSingle m A) : ℝ)⁻¹) (fun _ => by positivity)
      va (fun _ => hVA _ _) lab (fun t => K t.2) (fun _ => hK _) (fun _ => hKsum _) W hX hl hr
    simp only [← uniform_expect] at h
    exact h.trans (add_le_add (Real.sqrt_le_sqrt hd)
      (mul_le_mul_of_nonneg_left hAK (by norm_num)))
  have hA' : meanHS (fun t i => al t i - ar t i) ≤ √(2 * α) * (√d + 2 * √(2 * e)) := by
    have h := sampled_axis_hs_variation hC base (fun _ : I => 1) (fun _ => zero_le_one)
      word hword (fun i q w => VA i q * W w * (VA i q)ᴴ)
    simp only [one_mul, axisPairAvg, Function.update_self] at h
    have hh := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * α)] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hAMask (Real.sqrt_nonneg _))
    simpa only [meanHS, Fintype.expect_prod_type, al, ar, lab, vv, va] using hh
  have hpl := residual_mask_mean_le VP hVP PL (fun t => M t.1) (fun _ => hM _) (fun _ => hSq _)
    hX W hl hr
  have hpr := residual_mask_mean_le VP hVP PR (fun t => M t.2) (fun _ => hM _) (fun _ => hSq _)
    hX W hl hr
  have hPair' : meanHS (fun t i => pl t i - VP t * v t.1 i * (VP t)ᴴ) +
      meanHS (fun t i => pr t i - VP t * v t.2 i * (VP t)ᴴ) ≤ 4 * θ := by
    rw [meanHS_sub_comm pl, meanHS_sub_comm pr]
    have h := add_le_add hpl hpr
    change meanHS (fun t i => VP t * v t.1 i * (VP t)ᴴ - pl t i) +
      meanHS (fun t i => VP t * v t.2 i * (VP t)ᴴ - pr t i) ≤ _ at h
    linarith
  exact grid_variation_assembly hm v vv (fun _ => hVA _ _) VP hVP al ar pl pr
    hα hα1 henergy hθ hA' hAL' hAR' hPair'

end Papers.LowTotalDegree.Grid
