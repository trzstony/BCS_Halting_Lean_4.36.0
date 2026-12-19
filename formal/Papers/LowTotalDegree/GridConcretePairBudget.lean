module

public import Papers.LowTotalDegree.GridHiddenSlotBudget
public import Papers.LowTotalDegree.GridOrderedJoint
import Mathlib.Tactic

/-! Actual pair budget and the exact checked-point marginal. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Matrix Finset RevisedTensor StrategyMatrix
open scoped BigOperators MatrixOrder ComplexOrder

variable {Q S N G : Type} [Fintype Q] [Fintype S] [Fintype N] [Fintype G]

omit [Fintype S] [Fintype N] [Fintype G] in
/-- The hidden slot has exactly the uniform point marginal. -/
theorem grid_hidden_tested_expect (F : Q → ℝ) :
    (𝔼 t : HiddenPair Q, F (hiddenTested t)) = 𝔼 q, F q := by
  by_cases h : Nonempty Q
  · let : Nonempty Q := h
    rw [Fintype.expect_prod_type]
    have hh (b : Bool) : (𝔼 t : Q × Q, F (hiddenTested (b,t))) = 𝔼 q, F q := by
      rw [Fintype.expect_prod_type]
      cases b <;> simp [hiddenTested]
    simp only [hh, Fintype.expect_const]
  · let : IsEmpty Q := not_nonempty_iff.mp h
    simp

theorem grid_symbolProjector_isPOVM {H : Type} [Finite H] [DecidableEq H] (lab : H → S) :
    Comparison.IsPOVM (symbolProjector lab) := by
  refine ⟨?_, symbolProjector_complete lab⟩
  intro a
  let := Fintype.ofFinite H
  let P := symbolProjector lab a
  have hP : P.IsHermitian := symbolProjector_hermitian lab a
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rw [hP.eq, symbolProjector_idempotent lab a] at h
  exact h

omit [Fintype S] [Fintype N] [Fintype G] in
theorem grid_groupedE_symbolProjector [DecidableEq N] [DecidableEq G] [DecidableEq S]
    (a : S) (k : G → S) :
    groupedE (N := N) k a = symbolProjector (fun j : N × G => k j.2) a := by
  ext i j
  by_cases hij : i = j <;> simp [groupedE, symbolProjector, hij]

set_option maxHeartbeats 250000 in
-- Assemble both slots, the common point marginal, and the exact constants.
/-- The pair and conditional point losses are the two errors in the
replacement bound. The same lemma gives both the hidden RMS and the
sum of the two individual slot RMS values. -/
theorem grid_concrete_pair_budget [DecidableEq N] [DecidableEq G] [DecidableEq S]
    (VP : Q × Q → Matrix (N × G) N ℂ) (hVP : ∀ t, (VP t)ᴴ * VP t = 1)
    (f g : Q × Q → G → S)
    (M P : Q → S → Matrix N N ℂ)
    (hM : ∀ q, Comparison.IsPOVM (M q)) (hP : ∀ q, Comparison.IsPOVM (P q))
    (X : Matrix N N ℂ) {m : ℝ} (hm : 1 ≤ m) :
    let lab := hiddenLabel (fun t (j : N × G) => f t j.2) (fun t j => g t j.2)
    let δa := 𝔼 q, rectLoss X (M q) (P q)
    let δp := 𝔼 t : HiddenPair Q,
      rectLoss (VP t.2 * X) (symbolProjector (lab t)) (P (hiddenTested t))
    let ε := m * δa + δp
    let θ := 2 * √ε
    0 ≤ δa ∧ 0 ≤ δp ∧
    meanHS (fun t a =>
      localDilationError (VP t.2) (symbolProjector (lab t) a) (M (hiddenTested t) a) * X) ≤ θ ∧
    meanHS (fun t a => localDilationError (VP t) (groupedE (f t) a) (M t.1 a) * X) +
    meanHS (fun t a => localDilationError (VP t) (groupedE (g t) a) (M t.2 a) * X) ≤ 2 * θ := by
  let lab := hiddenLabel (fun t (j : N × G) => f t j.2) (fun t j => g t j.2)
  let δa := 𝔼 q, rectLoss X (M q) (P q)
  let δp := 𝔼 t : HiddenPair Q,
    rectLoss (VP t.2 * X) (symbolProjector (lab t)) (P (hiddenTested t))
  let ε := m * δa + δp
  let err (t : HiddenPair Q) a :=
    localDilationError (VP t.2) (symbolProjector (lab t) a) (M (hiddenTested t) a) * X
  have ha : 0 ≤ δa := expect_nonneg fun q _ => rectLoss_nonneg X (hM q) (hP q)
  have hp : 0 ≤ δp := expect_nonneg fun t _ => rectLoss_nonneg _
    (grid_symbolProjector_isPOVM (lab t)) (hP (hiddenTested t))
  have h := pair_effect_replacement_averaged (fun (t : HiddenPair Q) => VP t.2) (fun _ => hVP _)
    (fun t => symbolProjector (lab t)) (fun t => grid_symbolProjector_isPOVM (lab t))
    (fun t => M (hiddenTested t)) (fun t => P (hiddenTested t))
    (fun _ => hM _) (fun _ => hP _) X
  rw [grid_hidden_tested_expect (fun q => rectLoss X (M q) (P q))] at h
  have hroot : √(2 * δp) + √(2 * δa) ≤ 2 * √ε := by
    have hsum := grid_hidden_slot_rms (show 0 ≤ 2 * δp by positivity)
      (show 0 ≤ 2 * δa by positivity)
    rw [show (2 * δp + 2 * δa) / 2 = δp + δa by ring] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by dsimp [ε]; nlinarith only [mul_le_mul_of_nonneg_right hm ha])) (by norm_num))
  have he : meanHS err ≤ 2 * √ε := h.trans hroot
  refine ⟨ha, hp, he, ?_⟩
  have hslot := grid_hidden_slot_meanHS (fun t a => err (false, t) a)
    (fun t a => err (true, t) a)
  have hs (t : HiddenPair Q) a :
      (if t.1 then err (true, t.2) a else err (false, t.2) a) = err t a := by
    obtain ⟨b,t⟩ := t
    cases b <;> rfl
  simp only [hs] at hslot
  change _ ≤ 2 * (2 * √ε)
  simpa only [err, lab, hiddenLabel, hiddenTested, Bool.false_eq_true, ↓reduceIte,
    grid_groupedE_symbolProjector] using
      hslot.trans (mul_le_mul_of_nonneg_left he (by norm_num))

end Papers.LowTotalDegree.Grid
