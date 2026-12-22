module

public import Papers.LowTotalDegree.ProjectionPCPShortChosenGap
public import Papers.LowTotalDegree.ProjectionPCPShortDeterministicSupport
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORRepetition
public import Papers.LowTotalDegree.BCSHalting.ThreePlayerXORReduction
import Mathlib.Tactic

/-! Verify the exact hypotheses of the three-player XOR conversion on the
chosen short game, with repetition and noise independent of the formula. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortXORInputs

open Cslib.Logic.PL QuantumParallelRepetition
open BCSHalting.ThreePlayerXORRepetition BCSHalting.ThreePlayerXORReduction
open ProjectionPCPShortChosenGame ProjectionPCPShortChosenGap
open ProjectionPCPShortDeterministicSupport

def PerfectPolicy {X Y A B : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (G : Game X Y A B) : Prop :=
  ∃ (a : X → A) (b : Y → B),
    ∀ x y, 0 < G.questionWeight x y → G.predicate x y (a x) (b y) = true

theorem exists_fixed_xor_parameters (γ₀ ε η : ℝ)
    (hγ₀ : 0 < γ₀) (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ (p : ℚ) (t : ℕ), 0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 ∧ 0 < t ∧
      ∀ {V : Type} [Fintype V] (n : ℕ) (hn : 2 < n) (hV : Fintype.card V ≤ n)
        (φ : CNF V) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
        let game₀ := chosenGame n hn hV φ h₃ hφ
        let rep := game₀.repeat t
        (φ.Satisfiable → PerfectPolicy rep) ∧
        (γ₀ ≤ φ.unsatVal → entangledValue rep ≤ (1 - (1 - 2 * (p : ℝ)) ^ 2) * η ^ 2) := by
  obtain ⟨p, hp, hpε, hp₁⟩ := exists_rational_noise ε η hε hη h
  obtain ⟨g, hg, hg'⟩ := exists_rat_btwn (ProjectionPCPShortGap.gap_pos hγ₀)
  obtain ⟨t, ht, hrep⟩ := exists_xor_repetition 8 g (1 - 2 * (p : ℝ)) η
    (by decide) hg (by linarith) (by linarith) hη
  refine ⟨p, t, hp, hpε, hp₁, ht, ?_⟩
  intro V _ n hn hV φ hφ h₃
  dsimp only
  let game₀ := chosenGame n hn hV φ h₃ hφ
  constructor
  · intro hSat
    obtain ⟨a, b, hwin⟩ := chosen_perfect n hn hV φ hφ h₃ hSat
    have hlabel := predicate_of_perfect game₀ a b hwin
    exact ⟨(fun xs => a ∘ xs), (fun ys => b ∘ ys), fun x y hw =>
      repeated_perfect_labels game₀ a b hlabel t x y hw⟩
  · intro hunsat
    have hgap : (g : ℝ) ≤ 1 - entangledValue game₀ := by
      have hv := chosen_gap_of_lower_bound n hn hV φ hφ h₃ γ₀ hunsat
      linarith
    exact hrep ⟨0⟩ ⟨0⟩ game₀ (by norm_num [Fintype.card_fin, ZMod.card]) hgap

end Papers.LowTotalDegree.ProjectionPCPShortXORInputs
