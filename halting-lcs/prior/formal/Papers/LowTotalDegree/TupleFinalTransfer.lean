module

public import Papers.LowTotalDegree.TuplePrivateSeeds
public import Papers.LowTotalDegree.TuplePrediction
import Mathlib.Tactic

/-! Final same-state private-seed answer strategy. The uniform aggregate uses
only each player's own question, and its rejection compares to the true-seed
strategy plus the two one-party replacement energies. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset Matrix Cslib.Quantum EndToEnd DiagonalSampling
open scoped ComplexOrder

variable {U X Y A B ι κ : Type}
  [Fintype U] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Actual fixed local POVMs for the original verifier, with every probability
computed against the original density matrix. -/
theorem averaged_private_transfer {ρ : Density} (hρ : ρ.PosSemidef)
    (L₁ : U → X) (L₂ : U → Y)
    (M : U → POVM A ι) (N : U → POVM B κ) (D₁ : POVM A ι) (D₂ : POVM B κ)
    (hM : ∀ u, IsProjPOVM (M u)) (hN : ∀ u, IsProjPOVM (N u))
    (bad : U → A → B → Prop) {γ E₁ E₂ : ℝ}
    (hΓ : avg univ (fun u => MixedBlock.prob ρ (M u) (N u) (bad u)) ≤ γ)
    (h₁ : avg univ (fun u => avg (seedFiber L₁ (L₁ u)) (fun u₁ =>
        ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M u₁))) ≤ E₁)
    (h₂ : avg univ (fun u => avg (seedFiber L₂ (L₂ u)) (fun u₂ =>
        ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N u₂))) ≤ E₂) :
    avg univ (fun u =>
      MixedBlock.prob ρ (privateSeedAlice L₁ M D₁ (L₁ u)) (privateSeedBob L₂ N D₂ (L₂ u)) (bad u)) ≤
      3 * (γ + E₁ + E₂) := by
  have h := avg_mono univ (fun u _ => private_seed_reject_bound hρ L₁ L₂ M N D₁ D₂ hM hN u (bad u))
  rw [avg_scale, avg_add, avg_add] at h
  linarith

/-- Once the checked seedwise extraction and cross-seed estimates are supplied,
the actual local mixtures realize the manuscript's final rejection constant,
without modifying the state or requiring either original player to see the seed. -/
theorem private_answer_strategy {ρ : Density} (hρ : ρ.PosSemidef)
    (L₁ : U → X) (L₂ : U → Y)
    (M : U → POVM A ι) (N : U → POVM B κ) (D₁ : POVM A ι) (D₂ : POVM B κ)
    (hM : ∀ u, IsProjPOVM (M u)) (hN : ∀ u, IsProjPOVM (N u))
    (bad : U → A → B → Prop) {δ K r A' e Δ γ h₁ h₂ a₁ a₂ : ℝ}
    (hΓ : avg univ (fun u => MixedBlock.prob ρ (M u) (N u) (bad u)) ≤ γ)
    (hE₁ : avg univ (fun u => avg (seedFiber L₁ (L₁ u)) (fun u₁ =>
        ∑ k, answerLeftEnergy (MixedDensity.column hρ k) (M u) (M u₁))) ≤ 4 * h₁)
    (hE₂ : avg univ (fun u => avg (seedFiber L₂ (L₂ u)) (fun u₂ =>
        ∑ k, answerRightEnergy (MixedDensity.column hρ k) (N u) (N u₂))) ≤ 4 * h₂)
    (hr : r ≤ δ) (hA' : A' ≤ 8 * δ) (he : e ≤ 16 * K * δ)
    (hΔ : (9 : ℝ) / 10 ≤ Δ) (hn : 0 ≤ 30 * e + 3 * A')
    (hγ : γ ≤ 2 * r + 3 * e + (30 * e + 3 * A') / Δ)
    (hh₁ : h₁ ≤ 9 * (e + a₁)) (hh₂ : h₂ ≤ 9 * (e + a₂)) (ha : a₁ + a₂ ≤ A') :
    ∃ Alice : X → POVM A ι, ∃ Bob : Y → POVM B κ,
      avg univ (fun u => MixedBlock.prob ρ (Alice (L₁ u)) (Bob (L₂ u)) (bad u)) ≤
        (950 + 5200 * K) * δ := by
  refine ⟨privateSeedAlice L₁ M D₁, privateSeedBob L₂ N D₂, ?_⟩
  exact prediction_rejection_constant hr hA' he hΔ hn hγ hh₁ hh₂ ha
    (averaged_private_transfer hρ L₁ L₂ M N D₁ D₂ hM hN bad hΓ hE₁ hE₂)

end Papers.LowTotalDegree.Tuple
