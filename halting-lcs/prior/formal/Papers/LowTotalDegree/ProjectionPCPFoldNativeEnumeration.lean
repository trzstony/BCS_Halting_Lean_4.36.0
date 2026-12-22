module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRational
import Mathlib.Tactic

/-! The native ordered-product enumerator is exactly the finite repetition
sum over row occurrences. A support enumerator can choose any order by an
equivalence from row positions to the finite support. -/

@[expose] public section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeEnumeration

open Finset BCSHalting.ThreePlayerXORNative
open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeKernel ProjectionPCPFoldNativeScore
open ProjectionPCPFoldNativeRational

private theorem sum_flatMap {α β M : Type} [AddMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

/-- The exact multiplicity of every ordered repeated row occurs in the sum. -/
theorem sum_tuples_indices {α M : Type} [AddCommMonoid M] (l : List α) (k : ℕ)
    (f : List α → M) :
    ((tuples l k).map f).sum = ∑ a : Fin k → Fin l.length, f (List.ofFn fun i => l[a i]) := by
  induction k generalizing f with
  | zero =>
      simp only [tuples, List.map_singleton, List.sum_singleton, List.ofFn_zero, Fintype.sum_unique]
  | succ k ih =>
      rw [tuples, sum_flatMap, ← Fin.sum_univ_fun_getElem]
      simp only [List.map_map]
      simp_rw [ih]
      calc
        _ = ∑ a : Fin l.length × (Fin k → Fin l.length),
            f (l[a.1] :: List.ofFn (fun i => l[a.2 i])) := by
          rw [Fintype.sum_prod_type]
          rfl
        _ = _ := by
          refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin l.length)) _ _ ?_
          intro a
          simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem sum_tuples_equiv {α M E : Type} [AddCommMonoid M] [Fintype E]
    (l : List α) (k : ℕ) (row : E → α) (e : Fin l.length ≃ E)
    (hrow : ∀ i, l[i] = row (e i)) (f : List α → M) :
    ((tuples l k).map f).sum = ∑ a : Fin k → E, f (List.ofFn (row ∘ a)) := by
  rw [sum_tuples_indices]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k => e) _ _ ?_
  intro a
  change f (List.ofFn (fun i => l[a i])) = f (List.ofFn (fun i => row (e (a i))))
  simp only [hrow]

end Papers.LowTotalDegree.ProjectionPCPFoldNativeEnumeration
