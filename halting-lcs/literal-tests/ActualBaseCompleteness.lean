import JointPresentation
import HaltingLCSLocalUniform

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
open scoped BigOperators

namespace HaltingLCS.LiteralTests
open Papers.LowTotalDegree.BCSHalting HaltingGroupWitness
open HaltingLCS.LocalWeighted HaltingLCS.NormalizedTiling Turing

noncomputable section

variable (T : Wang.TileSet) (r : ℕ) (hr : 4 < r) (mark : Finset (Fin T.length))

abbrev BaseNames := JointName (ExactRegistry T r hr mark)
abbrev BaseRelators := ↥(Set.range (actualJointWord T r hr mark))

local instance : DecidableEq (BaseNames T r hr mark) := Classical.decEq _
local instance : DecidableEq (BaseRelators T r hr mark) := Classical.decEq _
local instance : Fintype (BaseRelators T r hr mark) := Fintype.ofFinite _

def actualBaseLayout : BaseGame.Layout
    (uniformRow (presentationWord T r hr mark) (actualJointMarker T r hr mark)
      (presentationWeight T r hr mark))
    (GlobalVar (presentationWord T r hr mark) (actualJointMarker T r hr mark)) :=
  uniformLayout (presentationWord T r hr mark) (actualJointMarker T r hr mark)
    (presentationWeight T r hr mark)

theorem actual_base_solution_from_model {G : Type} [Group G] [Finite G]
    (f : BaseNames T r hr mark → G)
    (hRel : ∀ a : ExactTicket T r hr mark, value f (actualJointWord T r hr mark a) = 1)
    (hW : value f (actualJointMarker T r hr mark) ≠ 1) :
    ∃ n, 0 < n ∧ Nonempty (BaseGame.OperatorSolution (actualBaseLayout T r hr mark) n) := by
  unfold actualBaseLayout
  have h : ∀ j : BaseRelators T r hr mark, value f (presentationWord T r hr mark j) = 1 := by
    rintro ⟨w, ⟨a,rfl⟩⟩
    exact hRel a
  exact quotient_uniform_operator_solution (presentationWord T r hr mark)
    (actualJointMarker T r hr mark) (presentationWeight T r hr mark) f h hW

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
  [DecidableEq Γ] [DecidableEq Λ] [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]

/-- The exact support-based presentation, with no generic registry
or model premise, yields an operator solution of the uniform base game. -/
theorem halting_actual_uniform_solution (M : TM0.Machine Γ Λ) (input : List Γ)
    (halts : (TM0.eval M input).Dom) :
    ∃ n, 0 < n ∧ Nonempty (BaseGame.OperatorSolution
      (actualBaseLayout (compiledTiles M input) r hr (compiledMarks M input)) n) := by
  obtain ⟨G, hGroup, hFinite, f, hRel, hW⟩ := halts_actual_joint_model r hr M input halts
  let _ : Group G := hGroup
  let _ : Finite G := hFinite
  exact actual_base_solution_from_model _ r hr _ f hRel hW

end
end HaltingLCS.LiteralTests

#print axioms HaltingLCS.LiteralTests.actual_base_solution_from_model
#print axioms HaltingLCS.LiteralTests.halting_actual_uniform_solution
