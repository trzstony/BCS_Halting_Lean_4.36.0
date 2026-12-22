module

public import Papers.LowTotalDegree.GridFreshPairStep
public import Papers.LowTotalDegree.GridFreshHiddenMass
public import Papers.LowTotalDegree.GridHiddenSlotBudget
import Mathlib.Tactic

/-! Combine the two oriented fresh-filter bounds on the original strategy. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q A N H I : Type} [Fintype Q] [Fintype A] [Fintype N] [Fintype H] [Fintype I]

omit [Fintype A] [Fintype N] [Fintype H] [Fintype I] in
theorem grid_pair_average_swap (R : Q × Q → ℝ) :
    (𝔼 t : Q × Q, R t.swap) = 𝔼 t, R t := by
  simp only [Fintype.expect_prod_type, Prod.swap_prod_mk]
  exact expect_comm _ _ _

open scoped Classical in
theorem grid_meanHS_pair_swap (R : Q × Q → A → Matrix H N ℂ) :
    meanHS (fun (t : Q × Q) a => R t.swap a) = meanHS R := by
  unfold meanHS
  exact congrArg Real.sqrt (grid_pair_average_swap (fun t => ∑ a, rectSquare (R t a)))

set_option maxHeartbeats 550000 in
-- Specialize the two oriented bounds at their actual norms.
open scoped Classical in
theorem grid_fresh_pair_cost [Nonempty Q]
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (V : Q × Q → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1) (x z : Q × Q → H → A)
    (table : I → Q → A) (U : I → Matrix N Unit ℂ)
    (hU : (1 - ∑ i, U i * (U i)ᴴ).PosSemidef)
    {X : Matrix N N ℂ} (hX : X.IsHermitian) (u : I → N → ℂ) (w : I → ℝ)
    (hw : ∀ i, (X * U i) * (X * U i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i)))
    {θ ε : ℝ} (hθ : θ ≤ 2 * √ε) (hε : 0 ≤ ε)
    (hθlift : meanHS (fun (t : HiddenPair Q) a =>
      localDilationError (V t.2) (symbolProjector (hiddenLabel x z t) a) (M (hiddenTested t) a) * X)
      ≤ θ)
    (W' : Option (Q → A) → Matrix N N ℂ) :
    let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
    let K q a := CFC.sqrt (M q a)
    let μ (t : Q × Q) (i : I) j := Complex.normSq ((V t *ᵥ u i) j)
    let q (t : HiddenPair Q × I) :=
      fineError (μ t.1.2 t.2) (hiddenLabel x z t.1) (table t.2 (hiddenTested t.1))
    let sp := ∑ t, hiddenColumnWeight p w t * q t
    let J := ∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, if
      x t.1.2 j ≠ table t.2 t.1.2.1 ∧ z t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
    blockDefect p M X ≤ 2 * ε →
    (∀ f, W' (some f) = ∑ q, (p q : ℂ) • ∑ i ∈ univ.filter (fun i => table i = f),
      (X * K q (table i q) * U i) * (X * K q (table i q) * U i)ᴴ) →
    let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
    √s' ≤ √(sp - J) + 10 * √ε := by
  let p (_ : Q) := (Fintype.card Q : ℝ)⁻¹
  let μ (t : Q × Q) (i : I) j := Complex.normSq ((V t *ᵥ u i) j)
  let q (t : HiddenPair Q × I) :=
    fineError (μ t.1.2 t.2) (hiddenLabel x z t.1) (table t.2 (hiddenTested t.1))
  let sp := ∑ t, hiddenColumnWeight p w t * q t
  let J := ∑ t : HiddenPair Q × I, hiddenColumnWeight p w t * ∑ j, if
    x t.1.2 j ≠ table t.2 t.1.2.1 ∧ z t.1.2 j ≠ table t.2 t.1.2.2 then μ t.1.2 t.2 j else 0
  let s' := ∑ f, (abstainingCosts p M (some f) * W' (some f)).trace.re
  let e := blockDefect p M X
  let E t a := symbolProjector (x t) a
  let F t a := symbolProjector (z t) a
  let tL t a := localDilationError (V t) (E t a) (M t.1 a) * X
  let tR t a := localDilationError (V t) (F t a) (M t.2 a) * X
  let θL := meanHS tL
  let θR := meanHS tR
  let Lx := gridFreshLoss p table (fun t i a => E t a *
      (F t (table i t.2) * V t * X * U i))
  let Lz := gridFreshLoss p table (fun t i a => F t.swap a *
      (E t.swap (table i t.2) * V t.swap * X * U i))
  dsimp only
  intro he hret
  have hEc (t : Q × Q) : ∑ a, (E t a)ᴴ * E t a = 1 := by
    simp only [(symbolProjector_hermitian (x t) _).eq, symbolProjector_idempotent, E,
      symbolProjector_complete]
  have hFc (t : Q × Q) : ∑ a, (F t a)ᴴ * F t a = 1 := by
    simp only [(symbolProjector_hermitian (z t) _).eq, symbolProjector_idempotent, F,
      symbolProjector_complete]
  have hLx : √s' ≤ √Lx + (θL + √e) + (θR + √e + √(2 * e)) :=
    grid_fresh_pair_oriented_cost M hM table U hU hX V hV E F hEc W' hret
  have hLz : √s' ≤ √Lz + (θR + √e) + (θL + √e + √(2 * e)) := by
    have h := grid_fresh_pair_oriented_cost M hM table U hU hX (fun t => V t.swap)
      (fun t => hV t.swap) (fun t => F t.swap) (fun t => E t.swap) (fun t => hFc t.swap) W' hret
    dsimp only at h
    change √s' ≤ √Lz + (meanHS (fun (t : Q × Q) => tR t.swap) + √e) +
      (meanHS (fun (t : Q × Q) => tL t.swap) + √e + √(2 * e)) at h
    rw [grid_meanHS_pair_swap tR, grid_meanHS_pair_swap tL] at h
    exact h
  have hθsum : θL + θR ≤ 2 * θ := by
    have h := grid_hidden_slot_meanHS tL tR
    have heq (t : HiddenPair Q) (a : A) :
        (if t.1 then tR t.2 a else tL t.2 a) =
          localDilationError (V t.2) (symbolProjector (hiddenLabel x z t) a)
            (M (hiddenTested t) a) * X := by
      obtain ⟨b, t⟩ := t
      cases b <;> rfl
    simp only [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hθlift (by norm_num))
  have hcap := grid_fresh_pair_constant_sum hε hθ hθsum he
  have h₁ : √s' ≤ √Lx + 10 * √ε := hLx.trans (by linarith only [hcap])
  have h₂ : √s' ≤ √Lz + 10 * √ε := hLz.trans (by linarith only [hcap])
  have hx : 0 ≤ Lx := by
    unfold Lx gridFreshLoss
    exact sum_nonneg fun t _ => mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      sum_nonneg fun a _ => ite_nonneg
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1 le_rfl)
  have hz : 0 ≤ Lz := by
    unfold Lz gridFreshLoss
    exact sum_nonneg fun t _ => mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      sum_nonneg fun a _ => ite_nonneg
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1 le_rfl)
  have heq : (Lx + Lz) / 2 = sp - J := by
    have h := grid_hidden_fresh_mass_eq p V x z table (fun i => X * U i) u w hw
    simpa only [Lx, Lz, E, F, Matrix.mul_assoc] using h
  have hh := grid_hidden_slot_fresh_norm hx hz h₁ h₂
  rw [heq, ← add_mul, show ((10 : ℝ) + 10) * √ε / 2 = 10 * √ε by ring] at hh
  exact hh

end Papers.LowTotalDegree.Grid
