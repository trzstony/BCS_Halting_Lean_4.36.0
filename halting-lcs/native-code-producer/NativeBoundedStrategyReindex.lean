import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part06

set_option autoImplicit false
set_option maxHeartbeats 400000
namespace HaltingLCS.NativeBoundedStrategyReindex

open QuantumParallelRepetition
open scoped BigOperators Kronecker ComplexOrder

noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def changeBasis (T : Strategy G) (eA : T.Alice ≃ P) (eB : T.Bob ≃ Q) : Strategy G := by
  let e := Equiv.prodCongr eA eB
  refine { Alice := P, Bob := Q
           state := ⟨T.state.matrix.submatrix e.symm e.symm,
             T.state.positive.submatrix e.symm, ?_⟩
           aliceMeasurement := fun x => reindexedPOVM eA (T.aliceMeasurement x)
           bobMeasurement := fun y => reindexedPOVM eB (T.bobMeasurement y) }
  change (∑ i, T.state.matrix (e.symm i) (e.symm i)) = 1
  calc
    _ = ∑ i, T.state.matrix i i := Equiv.sum_comp e.symm (fun i => T.state.matrix i i)
    _ = 1 := T.state.trace_one

theorem changeBasis_outcome (T : Strategy G) (eA : T.Alice ≃ P) (eB : T.Bob ≃ Q)
    (x : X) (y : Y) (a : A) (b : B) :
    (changeBasis T eA eB).outcomeProbability x y a b = T.outcomeProbability x y a b := by
  let e := Equiv.prodCongr eA eB
  change (Matrix.trace ((T.state.matrix.submatrix e.symm e.symm) *
    ((T.jointEffect x y a b).submatrix e.symm e.symm))).re =
     (Matrix.trace (T.state.matrix * T.jointEffect x y a b)).re
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  change (∑ i, (T.state.matrix * T.jointEffect x y a b) (e.symm i) (e.symm i)) =
    ∑ i, (T.state.matrix * T.jointEffect x y a b) i i
  exact Equiv.sum_comp e.symm (fun i : T.Alice × T.Bob =>
    (T.state.matrix * T.jointEffect x y a b) i i)

theorem changeBasis_win (T : Strategy G) (eA : T.Alice ≃ P) (eB : T.Bob ≃ Q) :
    (changeBasis T eA eB).winProbability = T.winProbability := by
  simp only [Strategy.winProbability, changeBasis_outcome]

def finStrategy (T : Strategy G) : Strategy G :=
  changeBasis T (Fintype.equivFin T.Alice) (Fintype.equivFin T.Bob)

theorem finStrategy_win (T : Strategy G) : (finStrategy T).winProbability = T.winProbability :=
  changeBasis_win _ _ _

theorem dimensions_positive (T : Strategy G) :
    0 < Fintype.card T.Alice ∧ 0 < Fintype.card T.Bob := by
  have hp : 0 < Fintype.card (T.Alice × T.Bob) := by
    by_contra! h
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa [Matrix.trace] using T.state.trace_one
  rw [Fintype.card_prod] at hp
  exact ⟨Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp⟩

end

end HaltingLCS.NativeBoundedStrategyReindex

#print axioms HaltingLCS.NativeBoundedStrategyReindex.changeBasis_win
