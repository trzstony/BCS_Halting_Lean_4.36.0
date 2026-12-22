module

public import Papers.LowTotalDegree.ProjectionPCPGap
import Mathlib.Tactic

/-! Compact an actual numerical PCP formula to its used variables,
preserving literal positions, clause multiplicities and the exact gap. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPCompactCNF

open Cslib.Logic.PL Turing.MultiTapeTM Cslib.Complexity SAT

def used (φ : CNF ℕ) : Finset ℕ := φ.vars.toFinset

abbrev Variable (φ : CNF ℕ) := Option ↥(used φ)

def compress (φ : CNF ℕ) (v : ℕ) : Variable φ :=
  if h : v ∈ used φ then some ⟨v, h⟩ else none

def formula (φ : CNF ℕ) : CNF (Variable φ) :=
  φ.relabel (compress φ)

def restrictAssignment (φ : CNF ℕ) (σ : ℕ → Bool) : Variable φ → Bool
  | none => false
  | some v => σ v.val

theorem restrict_compress (φ : CNF ℕ) (σ : ℕ → Bool) {v : ℕ} (hv : v ∈ φ.vars) :
    restrictAssignment φ σ (compress φ v) = σ v := by
  have hu : v ∈ used φ := List.mem_toFinset.mpr hv
  simp only [compress, dite_eq_left hu, restrictAssignment]

theorem length_eq (φ : CNF ℕ) : (formula φ).length = φ.length := List.length_map _

theorem width (φ : CNF ℕ) (h₃ : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ formula φ, c.length = 3 := by
  intro c hc
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hc
  rw [Clause.length_relabel, h₃ row hr]

theorem card_le_input (φ : CNF ℕ) :
    Fintype.card (Variable φ) ≤ (encCNF φ).length + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]
  exact Nat.add_le_add_right ((List.toFinset_card_le _).trans (length_vars_le φ)) 1

theorem count_extended (φ : CNF ℕ) (σ : Variable φ → Bool) :
    (formula φ).countUnsat σ = φ.countUnsat (σ ∘ compress φ) :=
  CNF.countUnsat_relabel φ _ σ

theorem count_restricted (φ : CNF ℕ) (σ : ℕ → Bool) :
    (formula φ).countUnsat (restrictAssignment φ σ) = φ.countUnsat σ := by
  rw [count_extended]
  exact CNF.countUnsat_congr fun v hv => restrict_compress φ σ hv

theorem unsatVal_eq (φ : CNF ℕ) : (formula φ).unsatVal = φ.unsatVal := by
  apply le_antisymm
  · apply (CNF.le_unsatVal_iff φ).mpr
    intro σ
    simpa only [length_eq, count_restricted] using (formula φ).unsatVal_le (restrictAssignment φ σ)
  · apply (CNF.le_unsatVal_iff (formula φ)).mpr
    intro σ
    simpa only [length_eq, count_extended] using φ.unsatVal_le (σ ∘ compress φ)

theorem satisfiable_iff (φ : CNF ℕ) : (formula φ).Satisfiable ↔ φ.Satisfiable := by
  rw [← CNF.unsatVal_eq_zero_iff, unsatVal_eq, CNF.unsatVal_eq_zero_iff]

end Papers.LowTotalDegree.ProjectionPCPCompactCNF
