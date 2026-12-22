module

public import Papers.LowTotalDegree.ProjectionPCPClauseLaw
import Mathlib.Tactic

/-! Handle the degenerate formulas before choosing a uniform clause.
The all-positive singleton formula is satisfiable, while the two
opposite repeated-literal clauses have exact unsatisfied fraction 1/2. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNonempty

open Cslib.Logic.PL

def yesFormula : CNF ℕ := [[(0, true), (0, true), (0, true)]]

def noFormula : CNF ℕ :=
  [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]]

def ensure (φ : CNF ℕ) : CNF ℕ :=
  if φ.isEmpty then yesFormula else φ

theorem ensure_of_ne_nil {φ : CNF ℕ} (h : φ ≠ []) : ensure φ = φ := by
  simp [ensure, List.isEmpty_iff, h]

theorem ensure_ne_nil (φ : CNF ℕ) : ensure φ ≠ [] := by
  by_cases h : φ = []
  · simp [ensure, h, yesFormula]
  · rwa [ensure_of_ne_nil h]

theorem yes_satisfiable : yesFormula.Satisfiable :=
  ⟨fun _ => true, by simp [yesFormula]⟩

theorem ensure_satisfiable_iff (φ : CNF ℕ) : (ensure φ).Satisfiable ↔ φ.Satisfiable := by
  by_cases h : φ = []
  · rw [h]
    constructor
    · intro _
      exact ⟨fun _ => true, CNF.eval_nil _⟩
    · intro _
      simpa only [ensure, List.isEmpty_nil, ite_true, Bool.true_eq] using yes_satisfiable
  · rw [ensure_of_ne_nil h]

theorem ensure_exact_width {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ ensure φ, c.length = 3 := by
  by_cases hn : φ = []
  · simp [ensure, hn, yesFormula]
  · rwa [ensure_of_ne_nil hn]

theorem ensure_preserves_positive_gap {φ : CNF ℕ} (h : 0 < φ.unsatVal) :
    (ensure φ).unsatVal = φ.unsatVal :=
  congrArg CNF.unsatVal (ensure_of_ne_nil
    (List.ne_nil_of_length_pos (CNF.length_pos_of_unsatVal_pos h)))

theorem no_count (σ : ℕ → Bool) : noFormula.countUnsat σ = 1 := by
  cases h : σ 0 <;> simp [noFormula, h, CNF.countUnsat]

theorem no_gap_exact : noFormula.unsatVal = 1 / 2 := by
  have hlen : noFormula.length = 2 := rfl
  refine le_antisymm ?_ ((CNF.le_unsatVal_iff _).2 fun σ => ?_)
  · simpa [no_count, hlen] using noFormula.unsatVal_le fun _ => false
  · simp [no_count, hlen]

end Papers.LowTotalDegree.ProjectionPCPNonempty
