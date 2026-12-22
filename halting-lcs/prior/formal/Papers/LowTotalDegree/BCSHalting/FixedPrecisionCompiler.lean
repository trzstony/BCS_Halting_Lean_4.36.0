module

public import Mathlib.Computability.Partrec

/-! A uniform precision cutoff proves existence of one total compiler,
without an algorithm for finding the cutoff itself. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.FixedPrecisionCompiler

variable {Input Output : Type} [Primcodable Input] [Primcodable Output]

/-- The order of the existential and universal quantifiers is essential:
the chosen precision is a constant shared by all inputs. -/
theorem reduce_with_uniform_precision
    (compile : ℕ → Input → Output) (hc : Computable₂ compile)
    (halts : Input → Prop) (yes no : Output → Prop)
    (hyes : ∀ n u, halts u → yes (compile n u))
    (hno : ∃ n₀, ∀ n ≥ n₀, ∀ u, ¬ halts u → no (compile n u)) :
    ∃ reduction : Input → Output, Computable reduction ∧
      (∀ u, halts u → yes (reduction u)) ∧
      (∀ u, ¬ halts u → no (reduction u)) := by
  obtain ⟨n₀, hn₀⟩ := hno
  exact ⟨compile n₀, hc.comp (Computable.const n₀) Computable.id,
    hyes n₀, hn₀ n₀ le_rfl⟩

omit [Primcodable Input] in
/-- Negating the uniform threshold yields a computable precision sequence
as an index set for counterexamples, with no assertion that their inputs or
witnesses are computably selectable. -/
theorem counterexamples_at_unbounded_precisions (fails : ℕ → Input → Prop)
    (h : ¬ ∃ n₀, ∀ n ≥ n₀, ∀ u : Input, ¬ fails n u) :
    ∀ lower, ∃ n ≥ lower, ∃ u, fails n u := by
  classical
  push Not at h
  exact h

end Papers.LowTotalDegree.BCSHalting.FixedPrecisionCompiler
