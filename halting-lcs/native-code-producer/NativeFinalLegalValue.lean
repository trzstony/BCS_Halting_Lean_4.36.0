import NativeFinalListGame
import Papers.LowTotalDegree.BCSHalting.OutcomeLegalize

/-! A two-bit encoding of Alice's four legal answers on the actual
serialized row. It preserves both questions and the hidden slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace HaltingLCS.NativeFinalListGame

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open HaltingLCS.ExplicitCompiler (FinalRow)

noncomputable section
variable (rows : List FinalRow) [Nonempty (Fin rows.length)]

def legalDecode (i : Fin rows.length) (a : Bool × Bool) :
    SampledComparisonGame.Answer :=
  (decodeThreeAnswer (rows.get i).rhs a).val

theorem legalDecode_parity (i : Fin rows.length) (a : Bool × Bool) :
    parity3 (legalDecode rows i a) = (rows.get i).rhs :=
  (decodeThreeAnswer (rows.get i).rhs a).property

def legalGame : Game (Fin rows.length) (Variable rows) (Bool × Bool) Bool where
  questionWeight := (game rows).questionWeight
  weight_nonneg := (game rows).weight_nonneg
  weight_normalized := (game rows).weight_normalized
  predicate i v a b := (game rows).predicate i v (legalDecode rows i a) b

theorem value_eq_legal :
    entangledValue (game rows) = entangledValue (legalGame rows) := by
  refine le_antisymm ?_ ?_
  · refine OutcomeLegalize.value_le
      (fun _ (a : SampledComparisonGame.Answer) => (a.1,a.2.1)) (fun _ => id) rfl ?_
    intro i v a b _ ha
    have hp : parity3 a = (rows.get i).rhs := (of_decide_eq_true ha).1
    change (game rows).predicate i v (legalDecode rows i (a.1,a.2.1)) b = true
    change (game rows).predicate i v (repairThreeAnswer (rows.get i).rhs a) b = true
    rwa [repairThreeAnswer_eq_of_legal hp]
  · exact OutcomeLegalize.value_le (legalDecode rows) (fun _ => id) rfl (fun _ _ _ _ _ h => h)

end
end HaltingLCS.NativeFinalListGame

#print axioms HaltingLCS.NativeFinalListGame.value_eq_legal
