module

public import Papers.LowTotalDegree.ProjectionPCPNativeHardness
public import Papers.LowTotalDegree.ProjectionPCPCompactBellScore
import Mathlib.Tactic

/-! Uniform repetition and noise for any explicit short projection
game, not only the earlier noncomputably named field presentation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldAmplification

open QuantumParallelRepetition ProjectionPCPShortTables ProjectionPCPShortXORInputs
open BCSHalting.ThreePlayerXORRepetition BCSHalting.ThreePlayerXORReduction
open ProjectionPCPCompactXOR ProjectionPCPCompactBell

abbrev RepetitionBound (k : ℕ) (gap r η : ℝ) :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : Game X Y (Fin 4) Bit),
    entangledValue G ≤ 1 - gap → entangledValue (G.repeat k) ≤ (1 - r ^ 2) * η ^ 2

theorem choose_parameters {gap ε η : ℝ} (hg : 0 < gap) (he : 0 < ε) (hη : 0 < η)
    (hs : 2 * ε + η < 1) :
    ∃ (p : ℚ) (k : ℕ),
      0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 ∧ 0 < k ∧
      RepetitionBound k gap (1 - 2 * (p : ℝ)) η := by
  obtain ⟨p, hp, hpe, hp₁⟩ := exists_rational_noise ε η he hη hs
  obtain ⟨g, hgp, hgg⟩ := exists_rat_btwn hg
  have hρ : 0 < (1 - 2 * (p : ℝ)) := by linarith
  have hρ₁ : (1 - 2 * (p : ℝ)) < 1 := by linarith
  obtain ⟨k, hk, hrep⟩ := exists_xor_repetition 8 g _ η (by decide) hgp hρ hρ₁ hη
  refine ⟨p, k, hp, hpe, hp₁, hk, ?_⟩
  intro X Y _ _ G hG
  exact hrep ⟨0⟩ ⟨0⟩ G (by norm_num [Fintype.card_fin, ZMod.card]) (by linarith)

variable {X Y : Type} [Fintype X] [Fintype Y]
  (G : Game X Y (Fin 4) Bit) (P : X → Y → Fin 4 → Bit)
  (hP : ∀ x y a b, G.predicate x y a b = true ↔ b = P x y a)

def repeatedProject (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → Fin 4) :
    Fin k → Bit := fun i => P (xs i) (ys i) (as i)

include hP in
theorem repeatedGraph (k : ℕ) (xs : Fin k → X) (ys : Fin k → Y) (as : Fin k → Fin 4)
    (bs : Fin k → Bit) :
    (G.repeat k).predicate xs ys as bs = true ↔ bs = repeatedProject P k xs ys as :=
  repeat_projection G P hP k xs ys as bs

theorem perfect_repeat (k : ℕ) (h : PerfectPolicy G) : PerfectPolicy (G.repeat k) := by
  obtain ⟨a, b, hgood⟩ := h
  exact ⟨fun xs => a ∘ xs, fun ys => b ∘ ys, repeated_perfect_labels G a b hgood k⟩

variable [DecidableEq X] [DecidableEq Y]

include hP in
theorem folded_bounds (k : ℕ) (p : ℚ) (gap ε η : ℝ) (hp : 0 < (p : ℝ))
    (hpe : (p : ℝ) ≤ ε) (hp₁ : (p : ℝ) < 1 / 2) (hη : 0 ≤ η)
    (hrep : RepetitionBound k gap (1 - 2 * (p : ℝ)) η) :
    let R := G.repeat k
    let P' := repeatedProject P k
    let r := 1 - 2 * (p : ℝ)
    (∑ q, |coefficient R P' 0 0 r q|) = 1 ∧
    (bellValue R P' 0 0 r = 2 * xorValue R P' 0 0 r - 1) ∧
    (PerfectPolicy G → 1 - ε ≤ xorValue R P' 0 0 r ∧ 1 - 2 * ε ≤ bellValue R P' 0 0 r) ∧
    (entangledValue G ≤ 1 - gap →
      bellValue R P' 0 0 r ≤ η ∧ xorValue R P' 0 0 r ≤ (1 + η) / 2) := by
  let R := G.repeat k
  let P' := repeatedProject P k
  let r := 1 - 2 * (p : ℝ)
  have hr : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hgraph := repeatedGraph G P hP k
  have hb := bddBias R P' 0 0 r hr hr₁ hgraph
  exact ⟨norm_one R P' 0 0 r hr hr₁.le, bell_eq_xor R P' 0 0 r hb,
    fun hgood => yes_bounds R P' 0 0 p ε
      (good_of_policy R P' 0 0 hgraph p ε hp hpe hp₁ (perfect_repeat G k hgood)) hb,
    fun hbad => no_bounds R P' 0 0 r η hη
      (good_of_gap R P' 0 0 hgraph r η hr hr₁ hη (hrep G hbad))⟩

end Papers.LowTotalDegree.ProjectionPCPFoldAmplification
