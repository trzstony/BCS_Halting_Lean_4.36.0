module

public import Papers.LowTotalDegree.GridDecode
import Mathlib.Tactic

/-! The exact one-dimensional grid robustness ratio. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {F S : Type} [Fintype F] [Nonempty F]

omit [Fintype F] [Nonempty F] in
theorem grid_axisWord_one (f : Point 1 F → S) (i : Fin 1) (x : Point 1 F) :
    axisWord f i x = fun a => f (fun _ => a) := by
  funext a
  change f (Function.update x i a) = f (fun _ => a)
  apply congrArg f
  funext j
  rw [Subsingleton.elim j i, Function.update_self]

open scoped Classical in
theorem grid_robust_one (C : Finset (F → S)) (hC : C.Nonempty) (f : Point 1 F → S) :
    ∃ h : Point 1 F → S, IsTensorWord (↑C : Set (F → S)) h ∧
      distance h f = axisCodeDistance C hC f := by
  let baseWord (a : F) := f (fun _ => a)
  obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_inf' hC (distance baseWord)
  let h (x : Point 1 F) := g (x 0)
  refine ⟨h, ?_, ?_⟩
  · intro i x
    rw [grid_axisWord_one]
    exact hg
  · have hf (a : F) (t : Point 0 F) : f (Fin.cons a t) = baseWord a := by
      congr 1
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [hj]
      rfl
    have hdist : distance h f = distance baseWord g := by
      unfold distance
      rw [Fin.expect_univ_cons]
      refine expect_congr rfl fun a _ => ?_
      simp only [h, Fin.cons_zero, hf, Fintype.expect_const, baseWord]
      simp only [mismatch, eq_comm]
    rw [hdist, ← heq]
    simp only [axisCodeDistance, grid_axisWord_one, Fintype.expect_const, baseWord,
      localCodeDistance]

end Papers.LowTotalDegree.Grid
