module

public import Papers.LowTotalDegree.TupleAxisPure
import Mathlib.Tactic

/-! The exact finite axis upper comparison in probability form, and its
extension from square-root columns to arbitrary normalized densities. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd StrategyMatrix RevisedTensor
open BCSHalting.RecoveryDistance (prob_eq_columns)
open _root_.Papers.LowTotalDegree.Dilation
open scoped ComplexOrder

variable {G S J ι κ : Type} [Fintype G] [Fintype S] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Zmat" => Matrix ι κ ℂ
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

theorem axis_offending_pure_prob_upper
    (Z : Zmat) (Q : POVM G κ) (hQ : IsProjPOVM Q) (bad : Finset G) (f : G → S) (j : G → J)
    (P : POVM S ι) (B : POVM S κ) (U : J → POVM S ι)
    (hP : IsProjPOVM P) (hB : IsProjPOVM B) (hU : ∀ j, IsProjPOVM (U j)) :
    (∑ jj, pr (hs Z) (U jj) Q (fun b g => g ∈ bad ∧ j g = jj ∧ b ≠ f g)) ≤
      3 * (pr (hs Z) P Q (fun b g => g ∈ bad ∧ b ≠ f g) +
        2 * pr (hs Z) P B (· ≠ ·) + 2 * ∑ jj, pr (hs Z) (U jj) B (· ≠ ·)) := by
  classical
  have h (jj : J) :
      pr (hs Z) (U jj) Q (fun b g => g ∈ bad ∧ j g = jj ∧ b ≠ f g) =
        ∑ g ∈ bad.filter (fun w => j w = jj),
          rectSquare ((1 - (U jj).effect (f g)) * Z * (Q.effect g)ᵀ) := by
    rw [axis_first_energy Z Q hQ _ f (U jj) (hU jj)]
    simp only [mem_filter, and_assoc]
  simp_rw [h, sum_filter]
  calc
    _ = ∑ g ∈ bad, ∑ jj, if j g = jj then
        rectSquare ((1 - (U jj).effect (f g)) * Z * (Q.effect g)ᵀ) else 0 := sum_comm
    _ = ∑ g ∈ bad, rectSquare ((1 - (U (j g)).effect (f g)) * Z * (Q.effect g)ᵀ) := by
      refine sum_congr rfl fun g _ => ?_
      simp
    _ ≤ _ := axis_offending_pure_upper Z Q hQ bad f j P B U hP hB hU

/-- No normalization or projective dilation is needed to obtain the operator
comparison on a mixed density. -/
theorem axis_offending_mixed_upper {ρ : Density} (hρ : ρ.PosSemidef)
    (Q : POVM G κ) (hQ : IsProjPOVM Q) (bad : Finset G) (f : G → S) (j : G → J)
    (P : POVM S ι) (B : POVM S κ) (U : J → POVM S ι)
    (hP : IsProjPOVM P) (hB : IsProjPOVM B) (hU : ∀ j, IsProjPOVM (U j)) :
    (∑ jj, MixedBlock.prob ρ (U jj) Q (fun b g => g ∈ bad ∧ j g = jj ∧ b ≠ f g)) ≤
      3 * (MixedBlock.prob ρ P Q (fun b g => g ∈ bad ∧ b ≠ f g) +
        2 * MixedBlock.prob ρ P B (· ≠ ·) +
        2 * ∑ jj, MixedBlock.prob ρ (U jj) B (· ≠ ·)) := by
  simp_rw [prob_eq_columns hρ]
  rw [Finset.sum_comm (s := (univ : Finset J)), Finset.sum_comm (s := (univ : Finset J))]
  refine (sum_le_sum fun k (_ : k ∈ (univ : Finset (ι × κ))) =>
    axis_offending_pure_prob_upper (MixedDensity.column hρ k) Q hQ bad f j P B U
      hP hB hU).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]

end Papers.LowTotalDegree.Tuple
