module

public import Papers.LowTotalDegree.ProjectionPCPShortChosenGame
public import Papers.LowTotalDegree.ProjectionPCPShortExplicitEndpoint
import Mathlib.Tactic

/-! The actual finite entangled gap at the manuscript's chosen parameters. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortChosenGap

open Cslib.Logic.PL QuantumParallelRepetition
open ProjectionPCPFieldBitChosenField ProjectionPCPChosenParameters
open ProjectionPCPShortChosenGame ProjectionPCPShortExplicitEndpoint

variable {V : Type} [Fintype V] (n : ℕ) (hn : 2 < n) (hV : Fintype.card V ≤ n)
  (φ : CNF V) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

set_option maxHeartbeats 2000000 in
-- Unify the supported question types at the chosen binary field parameters.
theorem chosen_gap :
    entangledValue (chosenGame n hn hV φ h₃ hφ) ≤
      1 - ProjectionPCPShortGap.gap φ.unsatVal := by
  classical
  exact finite_gap φ hφ h₃ (fun v => grid n hn ∘ place n hn hV v) (labels n)
    (points3 n) (points3 n).injective (points4 n) (points4 n).injective
    (outer_pos n hn) (chosen_inner n hn) (basis n) (read n) (read_one n) (bits_two n)
    (card_large n) (field_decode n) (field_decode_restriction n)

theorem chosen_gap_of_lower_bound (γ₀ : ℝ) (hγ : γ₀ ≤ φ.unsatVal) :
    entangledValue (chosenGame n hn hV φ h₃ hφ) ≤
      1 - ProjectionPCPShortGap.gap γ₀ := by
  apply (chosen_gap n hn hV φ hφ h₃).trans
  apply sub_le_sub_left
  unfold ProjectionPCPShortGap.gap
  exact div_le_div_of_nonneg_right hγ (by unfold BCSHalting.sharpBlockConstant; positivity)

end Papers.LowTotalDegree.ProjectionPCPShortChosenGap
