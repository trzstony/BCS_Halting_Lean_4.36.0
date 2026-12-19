import Papers.LowTotalDegree.BCSHalting.MatrixMachineSerialization

open Turing Papers.LowTotalDegree.BCSHalting

def immediateStop : TM0.Machine Bool Unit := fun _ _ => none

def noChecks : Empty → HaltingGroupWitness.Word (MatrixMachineWitness.Letter 0) :=
  Empty.elim

#eval ((MatrixMachineBase.layout 0 noChecks immediateStop []).support
  (.inl (.inl (.inr ())))).card

#print axioms MatrixMachineSerialization.fixedRows
#print axioms MatrixMachineSerialization.adjustableRows
