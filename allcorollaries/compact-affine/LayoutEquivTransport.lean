import GameEquivTransport
import Papers.LowTotalDegree.BCSHalting.BaseGameCompleteness

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace HaltingLCS.LayoutEquivTransport
open QuantumParallelRepetition Papers.LowTotalDegree.BCSHalting
open BaseGame

noncomputable section
variable {X Y V W : Type}
variable [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W] [Nonempty X] [Nonempty Y]

variable (L : Layout X V) (R : Layout Y W) (row : X ≃ Y) (name : V ≃ W)
variable (hs : ∀ i, (L.support i).map name.toEmbedding = R.support (row i))
variable (hb : ∀ i, L.rhs i = R.rhs (row i))

include hs in
theorem mem_iff (i : X) (v : V) : name v ∈ R.support (row i) ↔ v ∈ L.support i := by
  rw [← hs i]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

def answer : (V → Bool) ≃ (W → Bool) := name.arrowCongr (Equiv.refl Bool)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] theorem answer_apply (a : V → Bool) (w : W) : answer name a w = a (name.symm w) := rfl

include hs hb in
theorem legal_iff (i : X) (a : V → Bool) :
    legal R (row i) (answer name a) ↔ legal L i a := by
  have hp : (∏ j ∈ R.support (row i), intSign (answer name a j)) =
      ∏ j ∈ L.support i, intSign (a j) := by
    rw [← hs i, Finset.prod_map]
    simp
  rw [legal, legal, hp, ← hb i]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h j hj
    simpa using h (name j) (fun ha => hj ((mem_iff L R row name hs i j).mp ha))
  · intro h j hj
    exact h (name.symm j) (fun ha => hj (by
      have hh := (mem_iff L R row name hs i (name.symm j)).mpr ha
      simpa using hh))

include hs in
theorem weight_eq (i : X) (j : V) :
    (game R).questionWeight (row i) (name j) = (game L).questionWeight i j := by
  change (mass R (row i) (name j) : ℝ) = (mass L i j : ℝ)
  rw [mass_real, mass_real, ← hs i, Finset.card_map, ← Fintype.card_congr row
  ]
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

include hs hb in
theorem predicate_eq (i : X) (j : V) (a : V → Bool) (b : Bool) :
    (game R).predicate (row i) (name j) (answer name a) b =
      (game L).predicate i j a b := by
  change accept R (row i) (name j) (answer name a) b = accept L i j a b
  unfold accept
  simp only [mem_iff L R row name hs i, legal_iff L R row name hs hb i, answer_apply,
    Equiv.symm_apply_apply]

include hs hb in
theorem layout_value_eq : entangledValue (game L) = entangledValue (game R) :=
  GameEquivTransport.value_eq _ _ row name (answer name) (Equiv.refl Bool)
    (weight_eq L R row name hs) (predicate_eq L R row name hs hb)

end
end HaltingLCS.LayoutEquivTransport

#print axioms HaltingLCS.LayoutEquivTransport.layout_value_eq
