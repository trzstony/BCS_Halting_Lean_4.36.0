module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! The clause-evaluation bits are independent because arbitrary
values can be prescribed at the three distinct inner parameters.
This also handles repeated original variable locations: only the
inner parameters must be distinct. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPNodeReadout

open Finset Polynomial

variable {F : Type} [Field F] {p D : ℕ}

def readBits (nodes : Fin p → F) (read : F → Bool) (P : F[X]) : Fin p → Bool :=
  fun i => read (P.eval (nodes i))

theorem exists_readBits (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (read : F → Bool) (hZero : read 0 = false) (hOne : read 1 = true) (b : Fin p → Bool) :
    ∃ P : F[X], P.natDegree ≤ p - 1 ∧ readBits nodes read P = b := by
  let vals (i : Fin p) : F := if b i then 1 else 0
  let P := Lagrange.interpolate univ nodes vals
  have hP : P.natDegree ≤ p - 1 := by
    apply natDegree_le_of_degree_le
    simpa only [card_univ, Fintype.card_fin] using
      (Lagrange.degree_interpolate_le (s := (univ : Finset (Fin p))) vals hNodes.injOn)
  refine ⟨P, hP, funext fun i => ?_⟩
  change read (P.eval (nodes i)) = b i
  rw [show P.eval (nodes i) = vals i from
    Lagrange.eval_interpolate_at_node _ hNodes.injOn (mem_univ i)]
  cases hb : b i
  · simp [vals, hb, hZero]
  · simp [vals, hb, hOne]

theorem bounded_readBits_surjective (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (read : F → Bool) (hZero : read 0 = false) (hOne : read 1 = true) (hD : p - 1 ≤ D) :
    Function.Surjective (fun P : {P : F[X] // P.natDegree ≤ D} => readBits nodes read P.val) := by
  intro b
  obtain ⟨P, hP, he⟩ := exists_readBits nodes hNodes read hZero hOne b
  exact ⟨⟨P, hP.trans hD⟩, he⟩

/-- The extra auxiliary answer bit is independent of the three readout
bits, and has no effect on polynomial evaluation. -/
theorem bounded_readBits_aux_surjective (nodes : Fin p → F) (hNodes : Function.Injective nodes)
    (read : F → Bool) (hZero : read 0 = false) (hOne : read 1 = true) (hD : p - 1 ≤ D) :
    Function.Surjective (fun P : {P : F[X] // P.natDegree ≤ D} × Bool =>
      (readBits nodes read P.1.val, P.2)) := by
  rintro ⟨b, w⟩
  obtain ⟨P, hP⟩ := bounded_readBits_surjective nodes hNodes read hZero hOne hD b
  exact ⟨(P, w), Prod.ext hP rfl⟩

end Papers.LowTotalDegree.ProjectionPCPNodeReadout
