module

public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Tactic

/-! Index the exact three literal slots by `Fin 3`, and clauses by
positions in the original list. No assumption of distinct literals or
distinct clauses is made or needed. -/
@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPClause

open Cslib.Logic.PL

variable {V : Type}

def literal (c : Clause V) (h : c.length = 3) (i : Fin 3) : Literal V :=
  c[i.val]'(h.symm ▸ i.isLt)

/-- Index conversion preserves literal order and repetitions. -/
theorem literal_list (c : Clause V) (h : c.length = 3) :
    List.ofFn (literal c h) = c := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using h.symm
  · intro n ha hb
    simp only [List.getElem_ofFn, literal]

theorem eval_eq_true_iff (c : Clause V) (h : c.length = 3) (σ : V → Bool) :
    c.eval σ = true ↔ ∃ i : Fin 3, σ (literal c h i).1 = (literal c h i).2 := by
  rw [Clause.eval_eq_true_iff]
  conv_lhs => rw [← literal_list c h]
  simp only [List.mem_ofFn, exists_exists_eq_and]

def table (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3) (j : Fin φ.length) :
    Fin 3 → Literal V :=
  literal φ[j.val] (h _ (List.getElem_mem j.isLt))

/-- The original clause table can be reconstructed by indexing, even if
the same clause occurred at several list positions. -/
theorem table_list (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3) :
    List.ofFn (fun j => List.ofFn (table φ h j)) = φ := by
  have hRow (j : Fin φ.length) : List.ofFn (table φ h j) = φ[j.val] :=
    literal_list _ _
  simp only [hRow, List.ofFn_getElem]

theorem table_clause_eval (φ : CNF V) (h : ∀ c ∈ φ, c.length = 3)
    (σ : V → Bool) (j : Fin φ.length) :
    φ[j.val].eval σ = true ↔ ∃ i : Fin 3, σ (table φ h j i).1 = (table φ h j i).2 :=
  eval_eq_true_iff _ _ σ

end Papers.LowTotalDegree.ProjectionPCPClause
