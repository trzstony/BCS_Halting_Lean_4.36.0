module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
public import Papers.LowTotalDegree.BCSHalting.RepetitionGapArithmetic
import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false

namespace Papers.LowTotalDegree.BCSHalting.RepetitionIntegration

open QuantumParallelRepetition RepetitionGapArithmetic

/-- Rationally specified gap amplification with the actual all-win repeated game.
The exponential estimate is separated here to audit the numerical conversion. -/
theorem amplify_of_exponential
    {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B)
    (c : ℝ) (C g : ℚ) (hC : 0 < (C : ℝ)) (hCc : (C : ℝ) ≤ c)
    (hg : 0 < (g : ℝ)) (hgap : (g : ℝ) ≤ 1 - entangledValue G)
    (hrep : ∀ n : ℕ, 0 < n →
      repeatedEntangledValue G n ≤ Real.exp
        (-(c * ((1 - entangledValue G)^13 /
          ((1 - entangledValue G) + Real.log
            ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)))) * (n : ℝ)))) :
    entangledValue (G.repeat (count C g (Fintype.card A * Fintype.card B))) < 1 / 1000000 := by
  let M := Fintype.card A * Fintype.card B
  have hM : 0 < M := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hk, hcount⟩ := count_spec C g M (by exact_mod_cast hC) (by exact_mod_cast hg) hM
  have hδ : 1 - entangledValue G ≤ 1 := sub_le_self _ (entangledValue_nonneg G)
  have hv := hrep (count C g M) hk
  rw [← Nat.cast_mul] at hv
  exact repeated_value_lt _ c C g (1 - entangledValue G) M M (count C g M)
    hC hCc hg hgap hδ hM1 le_rfl hcount hv


end Papers.LowTotalDegree.BCSHalting.RepetitionIntegration
