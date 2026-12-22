module

public import Papers.LowTotalDegree.TuplePrediction
public import Papers.LowTotalDegree.BCSHalting.RecoveryDistance
import Mathlib.Tactic

/-! The three-link comparison in the five-prediction argument. Grouping outcomes
cannot create a mismatch; the comparison takes place on the unchanged state. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum StrategyMatrix
open BCSHalting.RecoveryDistance (chain3 prob_map prob_mono)
open scoped ComplexOrder

variable {F I X A ι κ : Type} [Fintype F] [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Recovers the component comparison against Alice's prediction, from the two
whole-tuple bounds and that branch's original comparison. -/
theorem prediction_chain {ρ : Density} (hρ : ρ.PosSemidef)
    (ev : X → A → I → F) (x : X) (i : I)
    (R : POVM F ι) (P : POVM A ι) (B : POVM (I → F) κ) (Q : POVM A κ) :
    MixedBlock.prob ρ R Q (fun b p => b ≠ ev x p i) ≤
      3 * (MixedBlock.prob ρ R B (fun b v => b ≠ v i) +
        MixedBlock.prob ρ P B (fun p v => ev x p ≠ v) +
        MixedBlock.prob ρ P Q (· ≠ ·)) := by
  classical
  let f : A → F := fun p => ev x p i
  let g : (I → F) → F := fun v => v i
  have h := chain3 hρ R (mapOutcome f P) (mapOutcome g B) (mapOutcome f Q)
  have he (T : POVM (I → F) κ) :
      MixedBlock.prob ρ R (mapOutcome g T) (· ≠ ·) =
        MixedBlock.prob ρ R T (fun b v => b ≠ g v) := by
    have hh := prob_map hρ R T id g (· ≠ ·)
    rwa [mapOutcome_id] at hh
  have he' : MixedBlock.prob ρ R (mapOutcome f Q) (· ≠ ·) =
      MixedBlock.prob ρ R Q (fun b p => b ≠ f p) := by
    have hh := prob_map hρ R Q id f (· ≠ ·)
    rwa [mapOutcome_id] at hh
  rw [he, he', prob_map hρ P B, prob_map hρ P Q] at h
  have h₁ := prob_mono hρ P B (bad := fun p v => f p ≠ g v)
    (worse := fun p v => ev x p ≠ v) (fun _ _ nd eq => nd (congrFun eq i))
  have h₂ := prob_mono hρ P Q (bad := fun p q => f p ≠ f q)
    (worse := (· ≠ ·)) (fun _ _ nd eq => nd (congrArg f eq))
  exact h.trans (by linarith)

variable {J : Type} [Fintype J]

/-- The actual five predictions can be charged together. Here the weighted sample
includes the independent seed and point, and `A` is the sum of the five original
conditional prediction losses. -/
theorem five_prediction_chain {ρ : Density} (hρ : ρ.PosSemidef)
    (ev : X → A → Fin 5 → F) (x : J → X)
    (w : J → ℝ) (hw : ∀ s, 0 ≤ w s)
    (R : Fin 5 → J → POVM F ι) (P : J → POVM A ι)
    (B : J → POVM (Fin 5 → F) κ) (Q : J → POVM A κ)
    {ε A' : ℝ}
    (hp : (∑ s, w s * MixedBlock.prob ρ (P s) (B s) (fun p v => ev (x s) p ≠ v)) ≤ ε)
    (hq : (∑ s, w s * MixedBlock.prob ρ (P s) (Q s) (· ≠ ·)) ≤ ε)
    (hr : (∑ i, ∑ s, w s * MixedBlock.prob ρ (R i s) (B s) (fun b v => b ≠ v i)) ≤ A') :
    (∑ i, ∑ s, w s * MixedBlock.prob ρ (R i s) (Q s) (fun b p => b ≠ ev (x s) p i)) ≤
      30 * ε + 3 * A' := by
  let a := fun i => ∑ s, w s * MixedBlock.prob ρ (R i s) (B s) (fun b v => b ≠ v i)
  have hf (i : Fin 5) :
      (∑ s, w s * MixedBlock.prob ρ (R i s) (Q s) (fun b p => b ≠ ev (x s) p i)) ≤
        3 * (a i + ε + ε) := by
    calc
      _ ≤ ∑ s, w s * (3 * (MixedBlock.prob ρ (R i s) (B s) (fun b v => b ≠ v i) +
          MixedBlock.prob ρ (P s) (B s) (fun p v => ev (x s) p ≠ v) +
          MixedBlock.prob ρ (P s) (Q s) (· ≠ ·))) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (prediction_chain hρ ev (x s) i (R i s) (P s) (B s) (Q s)) (hw s)
      _ = 3 * (a i + (∑ s, w s * MixedBlock.prob ρ (P s) (B s)
          (fun p v => ev (x s) p ≠ v)) + ∑ s, w s * MixedBlock.prob ρ (P s) (Q s) (· ≠ ·)) := by
        simp only [a, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        ring
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ i, 3 * (a i + ε + ε) := sum_le_sum fun i _ => hf i
    _ = 30 * ε + 3 * ∑ i, a i := by
      simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
        Fintype.card_fin, Nat.cast_ofNat]
      ring
    _ ≤ _ := by linarith

end Papers.LowTotalDegree.Tuple
