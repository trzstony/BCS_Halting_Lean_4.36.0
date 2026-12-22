import LayoutEquivTransport
import OrderedEmitValue
import SerializerPositive

set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped BigOperators

namespace HaltingLCS.SerializerValue
open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open ExplicitCompiler ConcreteBaseLayout HaltingLCS.Positive

noncomputable section
variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq V] [Nonempty X]
variable (source : BaseGame.Layout X V)
variable (rows : Array BaseRow) (B : ℕ) [Nonempty (Fin rows.size)]

/-- Exact row occurrence correspondence. All columns are numbered once,
even if an unused name has zero question mass. -/
structure FullFidelity where
  fit : Fits rows B
  sorted : Sorted rows
  rowEquiv : Fin rows.size ≃ X
  nameEquiv : Fin B ≃ V
  support_eq (i : Fin rows.size) :
    ((ConcreteBaseLayout.layout rows B fit sorted).support i).map nameEquiv.toEmbedding =
      source.support (rowEquiv i)
  rhs_eq (i : Fin rows.size) :
    (ConcreteBaseLayout.layout rows B fit sorted).rhs i = source.rhs (rowEquiv i)

def FullFidelity.positive (F : FullFidelity source rows B) : PositiveSerializerFidelity source rows B :=
  ⟨F.fit,F.sorted,F.rowEquiv,F.nameEquiv.toEmbedding,F.support_eq,F.rhs_eq⟩

theorem FullFidelity.value_eq (F : FullFidelity source rows B) :
    entangledValue (BaseGame.game (ConcreteBaseLayout.layout rows B F.fit F.sorted)) =
      entangledValue (BaseGame.game source) :=
  LayoutEquivTransport.layout_value_eq _ _ F.rowEquiv F.nameEquiv F.support_eq F.rhs_eq

end
end HaltingLCS.SerializerValue

#print axioms HaltingLCS.SerializerValue.FullFidelity.value_eq
