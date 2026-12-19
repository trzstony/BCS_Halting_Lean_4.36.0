module

public import Papers.LowTotalDegree.BCSHalting.RepetitionIntegration
import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part08

/-! Instantiate the rational repetition count with the ported unrestricted
finite-dimensional parallel repetition theorem. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RepetitionIntegration

open QuantumParallelRepetition RepetitionGapArithmetic

/-- One positive rational constant works for all finite games. A rational
lower bound on the gap and the answer alphabet sizes give an executable
count with all-win repeated value below the manuscript's target. -/
theorem exists_uniform_count_sound :
    ∃ C : ℚ, 0 < (C : ℝ) ∧ (C : ℝ) ≤ 1 / 2 ∧
      ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty A → Nonempty B → ∀ (G : Game X Y A B) (g : ℚ),
        0 < (g : ℝ) → (g : ℝ) ≤ 1 - entangledValue G →
        entangledValue (G.repeat (count C g (Fintype.card A * Fintype.card B))) < 1 / 1000000 := by
  obtain ⟨c, hc, hrep⟩ := distributionUniformExponential
  obtain ⟨C, hC, hCc, hhalf⟩ := exists_rational_constant c hc
  refine ⟨C, hC, hhalf, ?_⟩
  intro X Y A B _ _ _ _ hA hB G g hg hgap
  let _ := hA
  let _ := hB
  exact amplify_of_exponential G c C g hC hCc hg hgap
    (by simpa only [neg_mul] using hrep G hA hB (hg.trans_le hgap))

end Papers.LowTotalDegree.BCSHalting.RepetitionIntegration
