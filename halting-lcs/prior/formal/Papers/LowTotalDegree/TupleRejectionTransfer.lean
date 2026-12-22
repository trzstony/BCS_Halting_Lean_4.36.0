module

public import Papers.LowTotalDegree.RevisedTensor.DilationGram
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! Changing one projective answer measurement controls arbitrary rejection events,
not only equality tests. Restriction to rejecting outcomes is made before collapsing
the unchanged party's complete Gram sum. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix RevisedTensor
open _root_.Papers.LowTotalDegree.Dilation
open scoped ComplexOrder

variable {A B ι κ : Type} [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Zmat" => Matrix ι κ ℂ
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

omit [DecidableEq ι] [DecidableEq κ] in
private theorem rectSquare_three (U V W : Zmat) :
    rectSquare (U + V + W) ≤ 3 * (rectSquare U + rectSquare V + rectSquare W) := by
  simp only [rectSquare, ← hs_norm_sq, hs_add]
  have ht : ‖hs U + hs V + hs W‖ ≤ ‖hs U‖ + ‖hs V‖ + ‖hs W‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hCS : (‖hs U‖ + ‖hs V‖ + ‖hs W‖) ^ 2 ≤ 3 * (‖hs U‖ ^ 2 + ‖hs V‖ ^ 2 + ‖hs W‖ ^ 2) := by
    nlinarith [sq_nonneg (‖hs U‖ - ‖hs V‖), sq_nonneg (‖hs V‖ - ‖hs W‖),
      sq_nonneg (‖hs U‖ - ‖hs W‖)]
  exact hsq.trans hCS

private theorem proj_gram {A' N : Type} [Fintype A'] [Fintype N] [DecidableEq N]
    (M : POVM A' N) (hM : IsProjPOVM M) : ∑ a, (M.effect a)ᴴ * M.effect a = 1 := by
  have h (a : A') : (M.effect a)ᴴ * M.effect a = M.effect a := by
    rw [(M.posSemidef a).isHermitian.eq, hM a]
  simp only [h, M.sum_effect]

private theorem transpose_proj (N : POVM B κ) (hN : IsProjPOVM N) :
    IsProjPOVM (transposePOVM N) := by
  intro b
  change (N.effect b)ᵀ * (N.effect b)ᵀ = (N.effect b)ᵀ
  rw [← Matrix.transpose_mul, hN b]

/-- The one-party replacement energies in the original coefficient matrix. -/
noncomputable def answerLeftEnergy (Z : Zmat) (M M' : POVM A ι) : ℝ :=
  ∑ a, rectSquare ((M'.effect a - M.effect a) * Z)

noncomputable def answerRightEnergy (Z : Zmat) (N N' : POVM B κ) : ℝ :=
  ∑ b, rectSquare (Z * ((N'.effect b)ᵀ - (N.effect b)ᵀ))

open scoped Classical in
private theorem reject_squares (Z : Zmat) (M : POVM A ι) (N : POVM B κ)
    (hM : IsProjPOVM M) (hN : IsProjPOVM N) (bad : A → B → Prop) :
    EndToEnd.pr (hs Z) M N bad =
      ∑ a, ∑ b, if bad a b then rectSquare (M.effect a * Z * (N.effect b)ᵀ) else 0 := by
  classical
  unfold EndToEnd.pr
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [prob_hs_sq _ M N a b (hM a) (hN b), coeff_hs, hs_norm_sq, rectSquare]

/-- The three-term original-state perturbation bound of the answer reduction,
on an arbitrary rectangular coefficient matrix and arbitrary rejection relation. -/
theorem reject_transfer (Z : Zmat) (M M' : POVM A ι) (N N' : POVM B κ)
    (hM : IsProjPOVM M) (hM' : IsProjPOVM M') (hN : IsProjPOVM N) (hN' : IsProjPOVM N')
    (bad : A → B → Prop) :
    EndToEnd.pr (hs Z) M' N' bad ≤ 3 * (EndToEnd.pr (hs Z) M N bad +
      answerLeftEnergy Z M M' + answerRightEnergy Z N N') := by
  classical
  let l := fun a => (M'.effect a - M.effect a) * Z
  let r := fun b => Z * ((N'.effect b)ᵀ - (N.effect b)ᵀ)
  have hL (a : A) : (∑ b, rectSquare (l a * (N.effect b)ᵀ)) = rectSquare (l a) := by
    have hNH (b : B) : ((N.effect b)ᵀ)ᴴ = (N.effect b)ᵀ := (N.posSemidef b).transpose.isHermitian.eq
    calc
      _ = ∑ b, rectSquare (l a * ((N.effect b)ᵀ)ᴴ) :=
        sum_congr rfl fun b _ => by rw [hNH b]
      _ = (l a * (∑ b, ((N.effect b)ᵀ)ᴴ * (N.effect b)ᵀ) * (l a)ᴴ).trace.re :=
        right_gram_collapse _ _
      _ = _ := by
        have hsum := proj_gram (transposePOVM N) (transpose_proj N hN)
        change (∑ b, ((N.effect b)ᵀ)ᴴ * (N.effect b)ᵀ) = 1 at hsum
        rw [hsum, Matrix.mul_one, rectSquare_trace_output]
  have hR (b : B) : (∑ a, rectSquare (M'.effect a * r b)) = rectSquare (r b) := by
    rw [left_gram_collapse, proj_gram M' hM', Matrix.mul_one, rectSquare]
  have hspl (a : A) (b : B) : M'.effect a * Z * (N'.effect b)ᵀ =
      M.effect a * Z * (N.effect b)ᵀ + l a * (N.effect b)ᵀ + M'.effect a * r b := by
    simp only [l, r, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  rw [reject_squares Z M N hM hN bad, reject_squares Z M' N' hM' hN' bad]
  have hu (a : A) (b : B) :
      (if bad a b then rectSquare (M'.effect a * Z * (N'.effect b)ᵀ) else 0) ≤
        3 * ((if bad a b then rectSquare (M.effect a * Z * (N.effect b)ᵀ) else 0) +
          rectSquare (l a * (N.effect b)ᵀ) + rectSquare (M'.effect a * r b)) := by
    by_cases e : bad a b
    · rw [ite_eq_left e, ite_eq_left e, hspl]
      exact rectSquare_three _ _ _
    · simp only [ite_eq_right e, zero_add, rectSquare, ← hs_norm_sq]
      positivity
  calc
    _ ≤ ∑ a, ∑ b, 3 * ((if bad a b then rectSquare (M.effect a * Z * (N.effect b)ᵀ) else 0) +
        rectSquare (l a * (N.effect b)ᵀ) + rectSquare (M'.effect a * r b)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => hu a b
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, answerLeftEnergy, answerRightEnergy, hL, l, r]
      congr 2
      rw [Finset.sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))]
      exact sum_congr rfl fun b _ => hR b

/-- Lift the perturbation bound to every positive density on the unchanged spaces. -/
theorem density_reject_transfer {ρ : Density} (hρ : ρ.PosSemidef)
    (M M' : POVM A ι) (N N' : POVM B κ) (hM : IsProjPOVM M) (hM' : IsProjPOVM M')
    (hN : IsProjPOVM N) (hN' : IsProjPOVM N') (bad : A → B → Prop) :
    MixedBlock.prob ρ M' N' bad ≤ 3 * (MixedBlock.prob ρ M N bad +
      (∑ k, answerLeftEnergy (MixedDensity.column hρ k) M M') +
      (∑ k, answerRightEnergy (MixedDensity.column hρ k) N N')) := by
  rw [BCSHalting.RecoveryDistance.prob_eq_columns hρ,
    BCSHalting.RecoveryDistance.prob_eq_columns hρ]
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun k _ => reject_transfer _ M M' N N' hM hM' hN hN' bad

end Papers.LowTotalDegree.Tuple
