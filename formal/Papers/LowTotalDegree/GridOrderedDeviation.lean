module

public import Papers.LowTotalDegree.GridOrderedJoint
public import Papers.LowTotalDegree.GridPointProbability
public import Papers.LowTotalDegree.GridSlotRootBudget
import Mathlib.Tactic

/-! Turn the recorded operator lift errors into the actual fine-law slot
deviations in the exact weighted distribution. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H I : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype I]

omit [Fintype A] [Fintype N] [Fintype H] in
theorem grid_uniform_hidden_weights (w : I → ℝ) (F : HiddenPair Q → I → ℝ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    (∑ t, hiddenColumnWeight p w t * F t.1 t.2) =
      𝔼 t : HiddenPair Q, ∑ i, w i * F t i := by
  dsimp only
  rw [grid_uniform_expect_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [hiddenColumnWeight, HiddenPair, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, _root_.mul_inv_rev, one_div]
  ring

open scoped Classical in
/-- Obtain the nonnegative maximal slot deviation for each optimizer
column, controlled by the actual hidden-slot lift cost. -/
theorem grid_ordered_probability_deviation
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (f g : Q × Q → H → A) [Nonempty A]
    (M : Q → A → Matrix N N ℂ)
    (u : I → N → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, vectorSquare (u i) = 1)
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hdom : (X * X - ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i))).PosSemidef)
    {θ : ℝ}
    (hθ : meanHS (fun (t : HiddenPair Q) a =>
      localDilationError (V t.2) (symbolProjector (hiddenLabel f g t) a) (M (hiddenTested t) a) * X)
        ≤ θ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    ∃ lam : HiddenPair Q × I → ℝ, (∀ t, 0 ≤ lam t) ∧
      (∀ t a, |(∑ j, if hiddenLabel f g t.1 j = a then
        Complex.normSq ((V t.1.2 *ᵥ u t.2) j) else 0) -
        realForm (M (hiddenTested t.1) a) (u t.2) (u t.2)| ≤ lam t) ∧
      √(∑ t, hiddenColumnWeight p w t * (lam t) ^ 2) ≤ θ := by
  obtain ⟨dev, hn, hh, hcost⟩ := grid_slot_probability_deviation
      (fun (t : HiddenPair Q) => V t.2) (fun _ => hV _)
      (fun t a => symbolProjector (hiddenLabel f g t) a)
      (fun t a => M (hiddenTested t) a) u w hw hu hX hdom
  let lam (t : HiddenPair Q × I) := dev t.1 t.2
  refine ⟨lam, fun _ => hn _ _, ?_, ?_⟩
  · intro t a
    rw [grid_fine_symbol_probability]
    exact hh t.1 t.2 a
  · rw [grid_uniform_hidden_weights w (fun t i => (dev t i) ^ 2)]
    exact (Real.sqrt_le_sqrt hcost).trans hθ

open scoped Classical in
/-- The pair slot prediction mass and base point error have root
difference at most the slot effect-to-root RMS budget. -/
theorem grid_ordered_error_mass_stability [Nonempty Q]
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (f g : Q × Q → H → A) (M : Q → A → Matrix N N ℂ)
    (hM : ∀ q, Comparison.IsPOVM (M q))
    (table : I → Q → A) (u : I → N → ℂ) (w : I → ℝ)
    (hu : ∀ i, vectorSquare (u i) = 1)
    (U : I → Matrix N Unit ℂ)
    (hw : ∀ i, U i * (U i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i)))
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hU : (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef) {θ : ℝ}
    (hθ : meanHS (fun (t : HiddenPair Q) a =>
      localDilationError (V t.2) (symbolProjector (hiddenLabel f g t) a) (M (hiddenTested t) a) * X)
      ≤ θ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    let e := blockDefect p M X
    let q (t : HiddenPair Q × I) :=
      fineError (fun j => Complex.normSq ((V t.1.2 *ᵥ u t.2) j))
        (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
    let sp := ∑ t, hiddenColumnWeight p w t * q t
    let s := ∑ i, w i * ∑ x, p x * (1 - realForm (M x (table i x)) (u i) (u i))
    |√sp - √s| ≤ θ + √e := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let pt (_ : HiddenPair Q) := (Fintype.card (HiddenPair Q) : ℝ)⁻¹
  let e := blockDefect p M X
  let q (t : HiddenPair Q × I) :=
    fineError (fun j => Complex.normSq ((V t.1.2 *ᵥ u t.2) j))
      (hiddenLabel f g t.1) (table t.2 (hiddenTested t.1))
  let d (i : I) (x : Q) := 1 - realForm (M x (table i x)) (u i) (u i)
  let sp := ∑ t, hiddenColumnWeight p w t * q t
  let s := ∑ i, w i * ∑ x, p x * d i x
  let E (t : HiddenPair Q) a := symbolProjector (hiddenLabel f g t) a
  have hev (t : HiddenPair Q) : (V t.2)ᴴ * V t.2 = 1 := hV _
  have hslot (R : Q → ℝ) : (𝔼 t : HiddenPair Q, R (hiddenTested t)) = 𝔼 x, R x := by
    rw [Fintype.expect_prod_type, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    simp only [hiddenTested, ite_true, Bool.false_eq_true, ite_false,
      Fintype.expect_prod_type, Fintype.expect_const, Fintype.card_bool, Nat.cast_ofNat]
    ring
  have hroot := (grid_slot_sqrt_costs hiddenTested hslot M hM (fun t => V t.2) hev E hX hθ).1
  have hh := grid_slot_probability_error_stability pt (fun _ => by positivity)
    (fun t i a => a ≠ table i (hiddenTested t))
    (fun t => V t.2) hev E (fun _ _ => symbolProjector_hermitian _ _)
      (fun _ _ => symbolProjector_idempotent _ _)
    (fun t => M (hiddenTested t)) (fun _ a => (hM _).1 a) U u w hw hX hU
  have hE (t : HiddenPair Q) : Comparison.IsPOVM (fun a => (V t.2)ᴴ * E t a * V t.2) := by
    refine ⟨fun a => ?_, ?_⟩
    · have he : (E t a).PosSemidef ∧ (E t a) * E t a = E t a := by
        have h₁ : (E t a).IsHermitian := symbolProjector_hermitian _ _
        have h₂ : (E t a) * E t a = E t a := symbolProjector_idempotent _ _
        exact ⟨by simpa only [h₁.eq, h₂] using Matrix.posSemidef_conjTranspose_mul_self (E t a), h₂⟩
      exact he.1.conjTranspose_mul_mul_same _
    · rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hs : ∑ a, E t a = 1 := symbolProjector_complete _
      rw [hs, Matrix.mul_one, hev]
  have herr (t : HiddenPair Q) (i : I) (B : A → Matrix N N ℂ) (hB : Comparison.IsPOVM B) :
      (∑ a, if a ≠ table i (hiddenTested t) then w i * realForm (B a) (u i) (u i) else 0) =
        w i * (1 - realForm (B (table i (hiddenTested t))) (u i) (u i)) := by
    have he := grid_fineError_complement (fun a => realForm (B a) (u i) (u i))
      ((unit_povm_distribution B hB (u i) (hu i)).2) id (table i (hiddenTested t))
    unfold fineError at he
    simp only [id_eq, sum_ite_eq', mem_univ, ite_true] at he
    rw [← he, mul_sum]
    exact sum_congr rfl fun a _ => by by_cases h : a ≠ table i (hiddenTested t) <;> simp [h]
  have hBsum (t : HiddenPair Q) (i : I) :
      (∑ a, if a ≠ table i (hiddenTested t) then
        w i * realForm ((V t.2)ᴴ * E t a * V t.2) (u i) (u i) else 0) = w i * q (t, i) := by
    rw [herr t i _ (hE t)]
    rw [show q (t, i) = _ from grid_fine_symbol_error _ (hev t) (u i) (hu i) _ _]
  have hMsum (t : HiddenPair Q) (i : I) :
      (∑ a, if a ≠ table i (hiddenTested t) then
        w i * realForm (M (hiddenTested t) a) (u i) (u i) else 0) = w i * d i (hiddenTested t) :=
    herr t i _ (hM _)
  have hsp : (∑ t, pt t * ∑ i, w i * q (t, i)) = sp := by
    rw [← grid_uniform_expect_sum]
    exact (grid_uniform_hidden_weights w (fun t i => q (t, i))).symm
  have hs : (∑ t, pt t * ∑ i, w i * d i (hiddenTested t)) = s := by
    rw [← grid_uniform_expect_sum, ← grid_uniform_hidden_weights]
    exact grid_hidden_point_average p (by simp [p, nsmul_eq_mul, Fintype.card_ne_zero]) w d
  have hBtotal :
      (∑ t, pt t * ∑ i, ∑ a, @ite ℝ (a ≠ table i (hiddenTested t)) (Classical.propDecidable _)
        (w i * realForm ((V t.2)ᴴ * E t a * V t.2) (u i) (u i)) 0) = sp := by
    rw [← hsp]
    refine sum_congr rfl fun t _ => congrArg (pt t * ·) (sum_congr rfl fun i _ => ?_)
    refine Eq.trans ?_ (hBsum t i)
    exact sum_congr rfl fun a _ => by by_cases ha : a ≠ table i (hiddenTested t) <;> simp [ha]
  have hMtotal :
      (∑ t, pt t * ∑ i, ∑ a, @ite ℝ (a ≠ table i (hiddenTested t)) (Classical.propDecidable _)
        (w i * realForm (M (hiddenTested t) a) (u i) (u i)) 0) = s := by
    rw [← hs]
    refine sum_congr rfl fun t _ => congrArg (pt t * ·) (sum_congr rfl fun i _ => ?_)
    refine Eq.trans ?_ (hMsum t i)
    exact sum_congr rfl fun a _ => by by_cases ha : a ≠ table i (hiddenTested t) <;> simp [ha]
  rw [hBtotal, hMtotal] at hh
  have hneg (t : HiddenPair Q) (a : A) :
      rectSquare ((E t a * V t.2 - V t.2 * CFC.sqrt (M (hiddenTested t) a)) * X) =
      rectSquare ((V t.2 * CFC.sqrt (M (hiddenTested t) a) - E t a * V t.2) * X) := by
    rw [← neg_sub (V t.2 * CFC.sqrt (M (hiddenTested t) a)), Matrix.neg_mul, rectSquare_neg]
  have herr_eq :
      (∑ t, pt t * ∑ a, rectSquare
        ((E t a * V t.2 - V t.2 * CFC.sqrt (M (hiddenTested t) a)) * X)) =
        (meanHS fun t a => (V t.2 * CFC.sqrt (M (hiddenTested t) a) - E t a * V t.2) * X) ^ 2 := by
    have he0 : 0 ≤ 𝔼 t : HiddenPair Q, ∑ a,
        rectSquare ((V t.2 * CFC.sqrt (M (hiddenTested t) a) - E t a * V t.2) * X) :=
      expect_nonneg fun t _ => sum_nonneg fun a _ =>
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    rw [meanHS, Real.sq_sqrt he0, grid_uniform_expect_sum]
    exact sum_congr rfl fun t _ => congrArg (pt t * ·) (sum_congr rfl fun a _ => hneg t a)
  rw [herr_eq, meanHS, Real.sqrt_sq (Real.sqrt_nonneg _)] at hh
  exact hh.trans hroot


end Papers.LowTotalDegree.Grid
