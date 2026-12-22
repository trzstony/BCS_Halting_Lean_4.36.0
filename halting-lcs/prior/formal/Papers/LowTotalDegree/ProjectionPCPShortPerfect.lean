module

public import Papers.LowTotalDegree.ProjectionPCPShortVerifier
import Mathlib.Tactic

/-! Perfect classical completeness of the projection construction follows
from one set of encoded words. Alice's choice cannot depend on the slot. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortPerfect

open Matrix
open ProjectionPCPShortTables ProjectionPCPShortVerifier
open BCSHalting.RecoveryPuncturedDesign
open scoped BigOperators

variable {Name : Type} {I : Name → Type} [∀ i, Fintype (I i)]

def bit (v : ∀ i, I i → Bit) (x : Coordinate I) : Bit :=
  v x.1 ⬝ᵥ x.2.val

def honestLegal (v : ∀ i, I i → Bit) (q : AliceQuestion I) : Prop :=
  match q with
  | .uniform _ _ | .repair _ _ => True
  | .tested c => c.kind.legal (fun k => bit v (c.position k))

private theorem honest_even (v : ∀ i, I i → Bit) (i : Name) (p : OrderedPair (I i) Bit) :
    bit v ⟨i, entry p 2⟩ = bit v ⟨i, entry p 0⟩ + bit v ⟨i, entry p 1⟩ := by
  change v i ⬝ᵥ (p.val.1.val + p.val.2.val) = v i ⬝ᵥ p.val.1.val + v i ⬝ᵥ p.val.2.val
  exact dotProduct_add _ _ _

theorem all_slots (v : ∀ i, I i → Bit) (q : AliceQuestion I) (h : honestLegal v q) :
    ∃ a : Fin 4, ∀ k : Fin q.arity, q.read a k = bit v (q.position k) := by
  cases q with
  | uniform i p | repair i p =>
    obtain ⟨a, ha⟩ := evenTriple_complete (fun k => bit v ⟨i, entry p k⟩) (honest_even v i p)
    exact ⟨a, fun k => congrFun ha k⟩
  | tested c =>
    obtain ⟨a, ha⟩ := c.kind.read_complete _ h
    exact ⟨a, fun k => congrFun ha k⟩

open Classical in
def alice (v : ∀ i, I i → Bit) (q : AliceQuestion I) : Fin 4 :=
  if h : honestLegal v q then (all_slots v q h).choose else 0

theorem honest_projection (v : ∀ i, I i → Bit) (q : AliceQuestion I)
    (hq : honestLegal v q) (k : Fin q.arity) :
    projectedBit q (q.position k) (alice v q) = bit v (q.position k) := by
  rw [projectedBit_at, alice, dite_eq_left hq]
  exact (all_slots v q hq).choose_spec k

end Papers.LowTotalDegree.ProjectionPCPShortPerfect
