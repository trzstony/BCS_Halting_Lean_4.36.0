module

public import Papers.LowTotalDegree.ProjectionPCPCompactBell
import Mathlib.Tactic

/-! Rational decision cutoffs for all four approximation regimes in the
short-answer appendix. These are logical thresholds, not an assertion
that the remaining projection-game ticket compiler is polynomial time. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactThresholds

open BCSHalting.ThreePlayerBellThresholds

def EstimatesSeparate (lo hi : ℝ) (est : ℝ → ℝ → Prop) (q : ℚ) : Prop :=
  (∀ v z, hi ≤ v → est v z → (q : ℝ) < z) ∧
    ∀ v z, v ≤ lo → est v z → z < (q : ℝ)

theorem additive_cutoff {lo hi d : ℝ} (h : lo + d < hi - d) :
    ∃ q : ℚ, EstimatesSeparate lo hi (fun v z => |z - v| ≤ d) q := by
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn h
  exact ⟨q, fun v z hv hz => by
    have hh := (abs_le.mp hz).1
    linarith, fun v z hv hz => by
    have hh := (abs_le.mp hz).2
    linarith⟩

theorem one_sided_cutoff {lo hi r : ℝ} (hr : 0 < r) (h : lo < hi / r) :
    ∃ q : ℚ, EstimatesSeparate lo hi (fun v z => v / r ≤ z ∧ z ≤ v) q := by
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn h
  exact ⟨q, fun _ _ hv hz => hhi.trans_le ((div_le_div_of_nonneg_right hv hr.le).trans hz.1),
    fun _ _ hv hz => (hz.2.trans hv).trans_lt hlo⟩

theorem two_sided_cutoff {lo hi r : ℝ} (hr : 0 < r) (h : r * lo < hi / r) :
    ∃ q : ℚ, EstimatesSeparate lo hi (fun v z => v / r ≤ z ∧ z ≤ r * v) q := by
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn h
  exact ⟨q, fun _ _ hv hz => hhi.trans_le ((div_le_div_of_nonneg_right hv hr.le).trans hz.1),
    fun _ _ hv hz => (hz.2.trans (mul_le_mul_of_nonneg_left hv hr.le)).trans_lt hlo⟩

theorem xor_additive (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 4) :
    ∃ (ε η : ℝ) (q : ℚ), 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      EstimatesSeparate ((1 + η) / 2) (1 - ε) (fun v z => |z - v| ≤ d) q := by
  obtain ⟨ε, η, hε, hη, hsum, hsep⟩ := xor_additive_separation d hd h
  obtain ⟨q, hq⟩ := additive_cutoff hsep
  exact ⟨ε, η, q, hε, hη, hsum, hq⟩

theorem xor_one_sided (r : ℝ) (hr : 1 ≤ r) (h : r < 2) :
    ∃ (ε η : ℝ) (q : ℚ), 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      EstimatesSeparate ((1 + η) / 2) (1 - ε) (fun v z => v / r ≤ z ∧ z ≤ v) q := by
  obtain ⟨ε, η, hε, hη, hsum, hsep⟩ := xor_multiplicative_separation r hr h
  obtain ⟨q, hq⟩ := one_sided_cutoff (by linarith) hsep
  exact ⟨ε, η, q, hε, hη, hsum, hq⟩

theorem bell_additive (d : ℝ) (hd : 0 ≤ d) (h : d < 1 / 2) :
    ∃ (ε η : ℝ) (q : ℚ), 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      EstimatesSeparate η (1 - 2 * ε) (fun v z => |z - v| ≤ d) q := by
  obtain ⟨ε, η, hε, hη, hsum, hsep⟩ := bell_additive_separation d hd h
  obtain ⟨q, hq⟩ := additive_cutoff hsep
  exact ⟨ε, η, q, hε, hη, hsum, hq⟩

theorem bell_two_sided (r : ℝ) (hr : 1 ≤ r) :
    ∃ (ε η : ℝ) (q : ℚ), 0 < ε ∧ 0 < η ∧ 2 * ε + η < 1 ∧
      EstimatesSeparate η (1 - 2 * ε) (fun v z => v / r ≤ z ∧ z ≤ r * v) q := by
  obtain ⟨ε, η, hε, hη, hsum, hsep⟩ := bell_multiplicative_separation r hr
  obtain ⟨q, hq⟩ := two_sided_cutoff (by linarith) hsep
  exact ⟨ε, η, q, hε, hη, hsum, hq⟩

open Cslib.Logic.PL Cslib.Complexity QuantumParallelRepetition
open ProjectionPCPCompactGame ProjectionPCPCompactGraph ProjectionPCPCompactBell
open ProjectionPCPGap

set_option maxHeartbeats 1000000 in
-- All bounds refer to the same folded wire on dependent finite sets.
open Classical in
theorem cutoff_on_compact (bell : Bool) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (htotal : 2 * ε + η < 1)
    (est : ℝ → ℝ → Prop) (q : ℚ)
    (hcut : EstimatesSeparate (if bell then η else (1 + η) / 2)
      (if bell then 1 - 2 * ε else 1 - ε) est q) :
    ∃ (p : ℚ) (t : ℕ), 0 < (p : ℝ) ∧ (p : ℝ) < 1 / 2 ∧ 0 < t ∧
      ∀ (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
        let R := (wireGame φ hφ h₃).repeat t
        let P := repeatProject φ hφ h₃ t
        let r := 1 - 2 * (p : ℝ)
        let v := if bell then bellValue R P 0 0 r else xorValue R P 0 0 r
        (φ.Satisfiable → ∀ z, est v z → (q : ℝ) < z) ∧
        (φ ∈ (NonemptyGap (1 - gamma₀)).no → ∀ z, est v z → z < (q : ℝ)) := by
  obtain ⟨p, t, hp, _, hp₁, ht, hvals⟩ := folded_compact_values ε η hε hη htotal
  refine ⟨p, t, hp, hp₁, ht, ?_⟩
  intro φ hφ h₃
  obtain ⟨_, _, hyes, hno⟩ := hvals φ hφ h₃
  constructor
  · intro hs z hz
    apply hcut.1 _ z ?_ hz
    cases bell
    · exact (hyes hs).1
    · exact (hyes hs).2
  · intro hn z hz
    apply hcut.2 _ z ?_ hz
    cases bell
    · exact (hno hn).2
    · exact (hno hn).1

end Papers.LowTotalDegree.ProjectionPCPCompactThresholds
