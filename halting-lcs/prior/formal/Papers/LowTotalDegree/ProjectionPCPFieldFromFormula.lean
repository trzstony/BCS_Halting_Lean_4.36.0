module

public import Papers.LowTotalDegree.ProjectionPCPFieldPerfect
public import Papers.LowTotalDegree.ProjectionPCPClause
public import Papers.LowTotalDegree.ProjectionPCPGrid
import Mathlib.Tactic

/-! Embed the given indexed literals on the assignment grid and produce
an exact deterministic winning strategy for every satisfiable formula. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFieldFromFormula

open Cslib.Logic.PL BCSHalting LocalVerifierSampler
open ProjectionPCPClause ProjectionPCPGrid
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks ProjectionPCPFieldPerfect

variable {V F : Type} [Field F] [Fintype F] [DecidableEq F] {m q s ℓ h : ℕ}

def formulaConfig (φ : CNF V) (h₃ : ∀ c ∈ φ, c.length = 3) (site : V → Fin m → F)
    (e : F ≃ Fin q) (a : Fin 3 → F) (ha : Function.Injective a)
    (b : Fin 4 → F) (hb : Function.Injective b) : Config F m φ.length q :=
  ⟨e, fun j i => site (table φ h₃ j i).1, a, ha, b, hb⟩

def formulaSigns (φ : CNF V) (h₃ : ∀ c ∈ φ, c.length = 3) (j : Fin φ.length) (i : Fin 3) :
    Bool :=
  (table φ h₃ j i).2

/-- One pair of response functions succeeds throughout the original
branches, without seeing the hidden coins. -/
def Perfect (C : Config F m ℓ q) (s : ℕ) (read : F → Bool)
    (signs : Fin ℓ → Fin 3 → Bool) : Prop :=
  ∃ A : AliceQuestion F m ℓ s → Answer F s, ∃ B : BobQuestion F m ℓ s → F,
    (∀ j l t, let qs := lineQuestions j l (CanonicalVerifierLines.point C.labels l t)
      lineAccept (A qs.1) t (B qs.2) = true) ∧
    (∀ j t w u, let qs := innerQuestions C j t w u
      innerAccept C read signs j (A qs.1) u (B qs.2) = true) ∧
    ∀ j t w, let qs := outerQuestions C j t w
      outerAccept C read signs j (A qs.1) (B qs.2) = true

theorem perfect_of_polynomial (C : Config F m ℓ q) (s d : ℕ)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hc : 3 * d < 2 ^ s)
    (sat : ∀ j, ∃ i, read (MvPolynomial.eval (C.clausePoints j i) P) = signs j i) :
    Perfect C s read signs :=
  ⟨honestAlice C P, honestBob C P, honest_line_wins C P,
    honest_inner_wins C P hP hc read signs sat, honest_outer_wins C P hP hc read signs sat⟩

theorem perfect_of_satisfiable (φ : CNF V) (h₃ : ∀ c ∈ φ, c.length = 3)
    (place : V ↪ (Fin m → Fin h)) (grid : Fin h → F) (hg : Function.Injective grid)
    (e : F ≃ Fin q) (a : Fin 3 → F) (ha : Function.Injective a)
    (b : Fin 4 → F) (hb : Function.Injective b) (s : ℕ)
    (hSize : 3 * (m * (h - 1)) < 2 ^ s) (read : F → Bool) (hZero : read 0 = false)
    (hOne : read 1 = true) (hSat : φ.Satisfiable) :
    Perfect (formulaConfig φ h₃ (fun v => grid ∘ place v) e a ha b hb) s read
      (formulaSigns φ h₃) := by
  obtain ⟨σ, hσ⟩ := hSat
  obtain ⟨P, hP, hRead⟩ := exists_honest_polynomial grid hg place σ read hZero hOne
  refine perfect_of_polynomial _ s (m * (h - 1)) read (formulaSigns φ h₃) P hP hSize ?_
  intro j
  have hClause := (CNF.eval_eq_true_iff σ φ).1 hσ _ (List.getElem_mem j.isLt)
  obtain ⟨i, hi⟩ := (table_clause_eval φ h₃ σ j).1 hClause
  exact ⟨i, (hRead (table φ h₃ j i).1).trans hi⟩

end Papers.LowTotalDegree.ProjectionPCPFieldFromFormula
