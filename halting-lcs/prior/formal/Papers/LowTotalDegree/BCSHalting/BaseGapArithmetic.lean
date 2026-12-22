module

public import Papers.LowTotalDegree.BCSHalting.UpstreamGame
import Mathlib.Tactic

/-! Arithmetic at the end of the base spectral rounding step, separate
from the matrix estimate it consumes. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BaseGapArithmetic

open QuantumParallelRepetition

/-- The positive rational gap selected in the base-game compiler. -/
def rationalGap (p ξ A L : ℚ) : ℚ :=
  p * ξ ^ 4 / (64 * A ^ 2 * (L + 1) ^ 4)

theorem rationalGap_pos {p ξ A L : ℚ} (hp : 0 < p) (hξ : 0 < ξ) (hA : 0 < A)
    (hL : 0 ≤ L) : 0 < rationalGap p ξ A L := by
  unfold rationalGap
  positivity

theorem rationalGap_cast (p ξ A L : ℚ) :
    (rationalGap p ξ A L : ℝ) =
      (p : ℝ) * (ξ : ℝ) ^ 4 / (64 * (A : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 4) := by
  simp [rationalGap]

/-- At the stated gap the scalar estimate in the rounding argument is
at most half the compiler's target relator tolerance. -/
theorem rounding_budget {p ξ n m L η : ℝ} (hp : 0 < p) (hξ : 0 ≤ ξ)
    (hξ' : ξ ≤ 1 / 4) (hn : 1 ≤ n) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (_hη₀ : 0 ≤ η) :
    let A := 3 * n + m * L ^ 2
    let u := 2 * Real.sqrt (η / p)
    let E := 3 * n * u + m * L ^ 2 * u ^ 2
    η ≤ p * ξ ^ 4 / (64 * A ^ 2 * (L + 1) ^ 4) →
    u ≤ ξ ^ 2 / (4 * A * (L + 1) ^ 2) ∧ u ≤ 1 ∧
      (L + 1) * Real.sqrt E ≤ ξ / 2 := by
  let A := 3 * n + m * L ^ 2
  let B := L + 1
  let u := 2 * Real.sqrt (η / p)
  let E := 3 * n * u + m * L ^ 2 * u ^ 2
  change η ≤ p * ξ ^ 4 / (64 * A ^ 2 * B ^ 4) →
    u ≤ ξ ^ 2 / (4 * A * B ^ 2) ∧ u ≤ 1 ∧ B * Real.sqrt E ≤ ξ / 2
  intro hη
  have hA1 : 1 ≤ A := by
    dsimp [A]
    nlinarith only [hn, mul_nonneg hm (sq_nonneg L)]
  have hA : 0 < A := by linarith
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB : 0 < B := by linarith
  have hK : 0 < 4 * A * B ^ 2 := by positivity
  have h₀ : 0 ≤ u := by dsimp [u]; positivity
  have hsmall : u ≤ ξ ^ 2 / (4 * A * B ^ 2) := by
    have h : Real.sqrt (η / p) ≤ ξ ^ 2 / (8 * A * B ^ 2) := by
      apply (Real.sqrt_le_left (by positivity)).2
      have h' := div_le_div_of_nonneg_right hη hp.le
      convert h' using 1
      field_simp
      ; ring
    dsimp [u]
    calc
      _ ≤ 2 * (ξ ^ 2 / (8 * A * B ^ 2)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by field_simp ; ring
  have hB2 : 1 ≤ B ^ 2 := by nlinarith only [hB1, sq_nonneg (B - 1)]
  have hAB : 1 ≤ A * B ^ 2 := by
    simpa only [one_mul] using mul_le_mul hA1 hB2 (by norm_num : 0 ≤ (1 : ℝ)) hA.le
  have hK1 : 1 ≤ 4 * A * B ^ 2 := by linarith only [hAB]
  have hξ1 : ξ ^ 2 ≤ 1 := by
    have h' : ξ ≤ 1 := by linarith
    simpa only [one_pow] using (sq_le_sq₀ hξ (by norm_num : 0 ≤ (1 : ℝ))).2 h'
  have h₁ : u ≤ 1 := hsmall.trans ((div_le_one hK).2 (hξ1.trans hK1))
  have hE : E ≤ A * u := by
    have hu₂ : u ^ 2 ≤ u := by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right h₁ h₀
    have hh := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ m * L ^ 2 by positivity)
    dsimp [E, A]
    nlinarith only [hh]
  refine ⟨hsmall, h₁, ?_⟩
  have hb : E ≤ (ξ / (2 * B)) ^ 2 := by
    apply hE.trans
    calc
      _ ≤ A * (ξ ^ 2 / (4 * A * B ^ 2)) := mul_le_mul_of_nonneg_left hsmall hA.le
      _ = _ := by field_simp ; ring
  have hs := (Real.sqrt_le_left (show 0 ≤ ξ / (2 * B) by positivity)).2 hb
  calc
    _ ≤ B * (ξ / (2 * B)) := mul_le_mul_of_nonneg_left hs hB.le
    _ = _ := by field_simp

/-- Once rounding contradicts every strategy that meets the rejection
threshold, the same gap bounds the supremum over all finite dimensions. -/
theorem entangledValue_gap_of_obstruction {X Y P Q : Type} [Fintype X] [Fintype Y]
    [Fintype P] [Fintype Q] (G : Game X Y P Q) (g : ℝ) (hg : g ≤ 1)
    (h : ∀ S : Strategy G, ¬ (1 - S.winProbability ≤ g)) :
    entangledValue G ≤ 1 - g := by
  unfold entangledValue
  by_cases he : (Set.range (Strategy.winProbability (G := G))).Nonempty
  · apply csSup_le he
    rintro _ ⟨S, rfl⟩
    linarith only [lt_of_not_ge (h S)]
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
    linarith

end Papers.LowTotalDegree.BCSHalting.BaseGapArithmetic
