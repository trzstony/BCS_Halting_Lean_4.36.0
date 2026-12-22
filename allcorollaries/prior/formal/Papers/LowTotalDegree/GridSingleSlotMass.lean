module

public import Papers.LowTotalDegree.GridPointProbability
public import Papers.LowTotalDegree.BCSHalting.FreshNorm
import Mathlib.Tactic

/-! Consequences of the same local slot comparison for actual prediction
mass of the optimizer's weighted columns. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor BCSHalting
open scoped BigOperators MatrixOrder ComplexOrder

variable {T I A N H B : Type} [Fintype T] [Fintype I] [Fintype A]
  [Fintype N] [Fintype H] [Fintype B]

open scoped Classical in
noncomputable def gridMaskedColumnMass (p : T → ℝ) (keep : T → I → A → Prop)
    (P : T → A → Matrix H N ℂ) (U : I → Matrix N B ℂ) : ℝ :=
  ∑ t, p t * ∑ i, ∑ a, if keep t i a then rectSquare (P t a * U i) else 0

open scoped Classical in
/-- The original squared lift cost controls the difference of the two
masked masses in RMS, with coefficient one. -/
theorem grid_slot_masked_mass_stability
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (keep : T → I → A → Prop) (P R : T → A → Matrix H N ℂ)
    (U : I → Matrix N B ℂ) {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hU : (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef) :
    |√(gridMaskedColumnMass p keep P U) - √(gridMaskedColumnMass p keep R U)| ≤
      √(∑ t, p t * ∑ a, rectSquare ((P t a - R t a) * X)) := by
  have h₁ := fresh_one_leg_state_replacement p hp (fun _ => U) hX (fun _ => hU) P R keep
  have h₂ := fresh_one_leg_state_replacement p hp (fun _ => U) hX (fun _ => hU) R P keep
  have hswap (t : T) (a : A) :
      rectSquare ((R t a - P t a) * X) = rectSquare ((P t a - R t a) * X) := by
    rw [← neg_sub (P t a), Matrix.neg_mul, rectSquare_neg]
  simp only [hswap] at h₂
  unfold gridMaskedColumnMass
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

omit [Fintype T] [Fintype I] [Fintype A] in
/-- Squared weight of a projected column equals its actual fine
probability after compressing the lift projection. -/
theorem grid_slot_projected_column_probability
    (V : Matrix H N ℂ) {E : Matrix H H ℂ} (hE : E.IsHermitian) (hE₂ : E * E = E)
    (U : Matrix N B ℂ) (u : N → ℂ) (w : ℝ)
    (hU : U * Uᴴ = (w : ℂ) • vecMulVec u (star u)) :
    rectSquare (E * V * U) = w * realForm (Vᴴ * E * V) u u := by
  have hh : rectSquare (E * (V * U)) = ((V * U)ᴴ * E * (V * U)).trace.re := by
    simp only [rectSquare, Matrix.conjTranspose_mul, hE.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E E, hE₂]
  rw [Matrix.mul_assoc E V U, hh, Matrix.conjTranspose_mul]
  have ht : (Uᴴ * Vᴴ * E * (V * U)).trace.re = ((Vᴴ * E * V) * (U * Uᴴ)).trace.re := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Uᴴ]
    simp only [Matrix.mul_assoc]
  rw [ht, hU, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact congrArg (fun z : ℂ => w * z.re) (trace_column_outer (Vᴴ * E * V) u u)

omit [Fintype T] [Fintype I] [Fintype A] in
theorem grid_slot_baseline_column_probability [DecidableEq N]
    (V : Matrix H N ℂ) (hV : Vᴴ * V = 1) {M : Matrix N N ℂ} (hM : M.PosSemidef)
    (U : Matrix N B ℂ) (u : N → ℂ) (w : ℝ)
    (hU : U * Uᴴ = (w : ℂ) • vecMulVec u (star u)) :
    rectSquare (V * CFC.sqrt M * U) = w * realForm M u u := by
  let K := CFC.sqrt M
  have hK : K.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hK₂ : K * K = M := CFC.sqrt_mul_sqrt_self _ hM.nonneg
  change rectSquare (V * K * U) = _
  rw [Matrix.mul_assoc V K U]
  have htrace : rectSquare (V * (K * U)) = ((Uᴴ * M) * U).trace.re := by
    simp only [rectSquare, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, hK.eq, ← Matrix.mul_assoc K K U, hK₂]
  rw [htrace, Matrix.trace_mul_comm (Uᴴ * M) U]
  have hrot : (U * (Uᴴ * M)).trace = (M * (U * Uᴴ)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hrot, hU, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact congrArg (fun z : ℂ => w * z.re) (trace_column_outer M u u)

open scoped Classical in
/-- Translate the exact root-error budget into the scalar disagreement
masses of the weighted ensemble and the corresponding point predictor. -/
theorem grid_slot_probability_error_stability
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (keep : T → I → A → Prop)
    (V : T → Matrix H N ℂ) (hV : ∀ t, (V t)ᴴ * V t = 1)
    (E : T → A → Matrix H H ℂ) (hE : ∀ t a, (E t a).IsHermitian)
    (hE₂ : ∀ t a, E t a * E t a = E t a)
    (M : T → A → Matrix N N ℂ) (hM : ∀ t a, (M t a).PosSemidef)
    (U : I → Matrix N B ℂ) (u : I → N → ℂ) (w : I → ℝ)
    (hw : ∀ i, U i * (U i)ᴴ = (w i : ℂ) • vecMulVec (u i) (star (u i)))
    {X : Matrix N N ℂ} (hX : X.IsHermitian)
    (hU : (X * X - ∑ i, U i * (U i)ᴴ).PosSemidef) :
    |√(∑ t, p t * ∑ i, ∑ a, if keep t i a then
        w i * realForm ((V t)ᴴ * E t a * V t) (u i) (u i) else 0) -
      √(∑ t, p t * ∑ i, ∑ a, if keep t i a then
        w i * realForm (M t a) (u i) (u i) else 0)| ≤
      √(∑ t, p t * ∑ a, rectSquare ((E t a * V t - V t * CFC.sqrt (M t a)) * X)) := by
  have h := grid_slot_masked_mass_stability p hp keep
    (fun t a => E t a * V t) (fun t a => V t * CFC.sqrt (M t a)) U hX hU
  unfold gridMaskedColumnMass at h
  have he (t a i) := grid_slot_projected_column_probability (V t) (hE t a) (hE₂ t a)
    (U i) (u i) (w i) (hw i)
  have hroot (t a i) := grid_slot_baseline_column_probability (V t) (hV t) (hM t a)
    (U i) (u i) (w i) (hw i)
  simp only [he, hroot] at h
  exact h


end Papers.LowTotalDegree.Grid
