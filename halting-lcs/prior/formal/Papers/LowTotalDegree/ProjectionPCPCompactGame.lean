module

public import Papers.LowTotalDegree.ProjectionPCPCompactCNF
public import Papers.LowTotalDegree.ProjectionPCPShortXORInputs
import Mathlib.Tactic

/-! Mathematical correctness on the original numerical gap-PCP promise.
The polynomial-time emitter is certified separately from this construction. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPCompactGame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM QuantumParallelRepetition
open ProjectionPCPCompactCNF ProjectionPCPGap ProjectionPCPShortChosenGame
open ProjectionPCPShortChosenGap ProjectionPCPShortXORInputs ProjectionPCPShortDeterministicSupport

def size (φ : CNF ℕ) : ℕ := (encCNF φ).length + 2

theorem size_gt_two (φ : CNF ℕ) (hφ : 0 < φ.length) : 2 < size φ := by
  unfold size
  have hN : φ.length ≤ (encCNF φ).length := length_le_length_encList _ _
  omega

theorem card_le_size (φ : CNF ℕ) : Fintype.card (Variable φ) ≤ size φ :=
  (card_le_input φ).trans (by simp [size])

section Wire

variable (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3)

def wireGame :=
  chosenGame (size φ) (size_gt_two φ hφ) (card_le_size φ) (formula φ)
    (width φ h₃) (by rwa [length_eq])

theorem yes_policy (hSat : φ.Satisfiable) : PerfectPolicy (wireGame φ hφ h₃) := by
  obtain ⟨a, b, h⟩ := chosen_perfect (size φ) (size_gt_two φ hφ) (card_le_size φ)
    (formula φ) (by rwa [length_eq]) (width φ h₃) ((satisfiable_iff φ).mpr hSat)
  exact ⟨a, b, predicate_of_perfect (wireGame φ hφ h₃) a b h⟩

theorem no_gap (hno : φ ∈ (NonemptyGap (1 - gamma₀)).no) :
    entangledValue (wireGame φ hφ h₃) ≤ 1 - ProjectionPCPShortGap.gap gamma₀ := by
  have hs : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
  have hg := ((mem_no_GapExactThreeSAT hs).1 hno.1).2
  have hV : gamma₀ ≤ (formula φ).unsatVal := by
    rw [unsatVal_eq]
    linarith
  exact chosen_gap_of_lower_bound (size φ) (size_gt_two φ hφ) (card_le_size φ)
    (formula φ) (by rwa [length_eq]) (width φ h₃) gamma₀ hV

end Wire

theorem exists_repeated_promise (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (h : 2 * ε + η < 1) :
    ∃ (p : ℚ) (t : ℕ), 0 < (p : ℝ) ∧ (p : ℝ) ≤ ε ∧ (p : ℝ) < 1 / 2 ∧ 0 < t ∧
      ∀ (φ : CNF ℕ) (hφ : 0 < φ.length) (h₃ : ∀ c ∈ φ, c.length = 3),
        let rep := (wireGame φ hφ h₃).repeat t
        (φ.Satisfiable → PerfectPolicy rep) ∧
        (φ ∈ (NonemptyGap (1 - gamma₀)).no →
          entangledValue rep ≤ (1 - (1 - 2 * (p : ℝ)) ^ 2) * η ^ 2) := by
  obtain ⟨p, t, hp, hpε, hp₁, ht, hgame⟩ :=
    exists_fixed_xor_parameters gamma₀ ε η gamma₀_pos hε hη h
  refine ⟨p, t, hp, hpε, hp₁, ht, ?_⟩
  intro φ hφ h₃
  have hpos : 0 < (formula φ).length := by rwa [length_eq]
  obtain ⟨hy, hn⟩ := hgame (size φ) (size_gt_two φ hφ) (card_le_size φ)
    (formula φ) hpos (width φ h₃)
  constructor
  · intro hSat
    exact hy ((satisfiable_iff φ).mpr hSat)
  · intro hno
    apply hn
    have hs : 1 - gamma₀ < 1 := by linarith [gamma₀_pos]
    have hg := ((mem_no_GapExactThreeSAT hs).1 hno.1).2
    rw [unsatVal_eq]
    linarith

end Papers.LowTotalDegree.ProjectionPCPCompactGame
