module

public import Papers.LowTotalDegree.ProjectionPCPShortLaw
import Mathlib.Tactic

/-! Uniform hidden slots are retained as a dependent sample before the
question pair is formed. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortSlots

open Finset ProjectionPCPShortTables ProjectionPCPShortVerifier ProjectionPCPShortLaw
open scoped BigOperators

variable {Name : Type} {I : Name → Type}

abbrev Slot (I : Name → Type) := (c : Constraint I) × Fin c.kind.arity

def coordinate (x : Slot I) : Coordinate I := x.1.position x.2

def uniformSlot (μ : Average (Constraint I)) : Average (Slot I) where
  average f := μ.average (fun c => 𝔼 k : Fin c.kind.arity, f ⟨c, k⟩)
  mono f g h := by
    apply μ.mono
    intro c
    simp only [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun k _ => h ⟨c, k⟩)) (Nat.cast_nonneg _)
  const a := by
    have ha (c : Constraint I) : (𝔼 _k : Fin c.kind.arity, a) = a := by
      have hp : 0 < c.kind.arity := by cases c.kind <;> norm_num [Kind.arity]
      let _ : Nonempty (Fin c.kind.arity) := ⟨⟨0, hp⟩⟩
      exact Fintype.expect_const _
    simp_rw [ha]
    exact μ.const a
  add f g := by
    simp only [Finset.expect_add_distrib, Average.add]
  scale a f := by
    simp only [← Finset.mul_expect, Average.scale]

def occurrenceLaw (μ : Average (Constraint I)) : Average (Coordinate I) where
  average f := (uniformSlot μ).average (fun x => f (coordinate x))
  mono _ _ h := (uniformSlot μ).mono (fun x => h (coordinate x))
  const := (uniformSlot μ).const
  add f g := (uniformSlot μ).add (fun x => f (coordinate x)) (fun x => g (coordinate x))
  scale a f := (uniformSlot μ).scale a (fun x => f (coordinate x))

end Papers.LowTotalDegree.ProjectionPCPShortSlots
