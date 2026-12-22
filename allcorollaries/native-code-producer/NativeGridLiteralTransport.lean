import NativeGridLiteralIncidence
import NativeIncidencePullback
import GameEquivTransport
import NativeBoundedSuccessPadding

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace HaltingLCS.NativeGridFeasibility.LiteralWire

open NativeFinalListGame NativeRowSyntax
open NativeHaltingLCSSpecification (Decoded)
open ExplicitCompiler OrderedEmitValue
open Papers.LowTotalDegree.BCSHalting SampledComparisonGame QuantumParallelRepetition
open scoped BigOperators

section Transport

variable (L : List FinalWord) (hL : ∀ r ∈ L, ValidEncodedRow r)
variable [Nonempty (Fin (Decoded L).length)]

theorem numeric_nonempty : 0 < (rows L).length :=
  Fin.pos (rowEquiv L (Classical.choice inferInstance))

noncomputable def orig := NativeFinalListGame.game (Decoded L)
noncomputable def raw := rawGame (rows L) (numeric_nonempty L)
noncomputable def num := numericGame (rows L) (numeric_nonempty L)

noncomputable def rawToOrig (S : Strategy (raw L)) : Strategy (orig L) :=
  IncidencePullback.pull (orig L) S (rowEquiv L) (numericName L hL)

theorem rawToOrig_win (S : Strategy (raw L)) :
    (rawToOrig L hL S).winProbability = S.winProbability :=
  IncidencePullback.pull_score (orig L) (raw L) S (rowEquiv L) (numericName L hL)
    (fun _ => NativeFinalListGame.listMass (Decoded L))
    Prod.snd (NativeFinalListGame.send (Decoded L)) rfl
    (rawWeight_eq L (numeric_nonempty L) hL)
    (support_predicate_eq L (numeric_nonempty L) hL)

noncomputable def nameInv : Fin (bound (rows L)) → Variable (Decoded L) :=
  Function.invFun (numericName L hL)

theorem nameInv_numericName (v : Variable (Decoded L)) :
    nameInv L hL (numericName L hL v) = v :=
  Function.leftInverse_invFun (numericName_injective L hL) v

noncomputable def origToRaw (S : Strategy (orig L)) : Strategy (raw L) :=
  IncidencePullback.pull (raw L) S (rowEquiv L).symm (nameInv L hL)

theorem origToRaw_win (S : Strategy (orig L)) :
    (origToRaw L hL S).winProbability = S.winProbability := by
  apply IncidencePullback.pull_score (raw L) (orig L) S (rowEquiv L).symm (nameInv L hL)
    (fun _ => NativeFinalListGame.listMass (Decoded L))
    (rowEquiv L ∘ Prod.snd) (numericName L hL ∘ NativeFinalListGame.send (Decoded L))
  · exact rawWeight_eq L (numeric_nonempty L) hL
  · have hx : (rowEquiv L).symm ∘ (rowEquiv L ∘ Prod.snd) =
        (Prod.snd : Fin 3 × Fin (Decoded L).length → Fin (Decoded L).length) := by
      funext i; exact (rowEquiv L).symm_apply_apply i.2
    have hy : nameInv L hL ∘ (numericName L hL ∘ NativeFinalListGame.send (Decoded L)) =
        NativeFinalListGame.send (Decoded L) := by
      funext i; exact nameInv_numericName L hL _
    rw [hx,hy]
    rfl
  · intro i a b
    simp only [Function.comp_apply, Equiv.symm_apply_apply, nameInv_numericName]
    exact (support_predicate_eq L (numeric_nonempty L) hL i a b).symm

noncomputable def rawToNumeric (S : Strategy (raw L)) : Strategy (num L) :=
  GameEquivTransport.pull (num L) S (Equiv.refl _) (Equiv.refl _) answerEquiv boolEquiv

theorem rawToNumeric_win (S : Strategy (raw L)) :
    (rawToNumeric L S).winProbability = S.winProbability :=
  GameEquivTransport.pull_score (Equiv.refl _) (Equiv.refl _) answerEquiv boolEquiv
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) S

noncomputable def numericToRaw (S : Strategy (num L)) : Strategy (raw L) :=
  GameEquivTransport.pull (raw L) S (Equiv.refl _) (Equiv.refl _) answerEquiv.symm boolEquiv.symm

theorem numericToRaw_win (S : Strategy (num L)) :
    (numericToRaw L S).winProbability = S.winProbability := by
  apply GameEquivTransport.pull_score (Equiv.refl _) (Equiv.refl _) answerEquiv.symm boolEquiv.symm
  · intros; rfl
  · intro x y a b
    change (raw L).predicate x y (answerEquiv (answerEquiv.symm a)) (boolEquiv (boolEquiv.symm b)) = _
    simp

noncomputable def origToNumeric (S : Strategy (orig L)) : Strategy (num L) :=
  rawToNumeric L (origToRaw L hL S)

noncomputable def numericToOrig (S : Strategy (num L)) : Strategy (orig L) :=
  rawToOrig L hL (numericToRaw L S)

theorem origToNumeric_win (S : Strategy (orig L)) :
    (origToNumeric L hL S).winProbability = S.winProbability := by
  rw [origToNumeric, rawToNumeric_win, origToRaw_win]

theorem numericToOrig_win (S : Strategy (num L)) :
    (numericToOrig L hL S).winProbability = S.winProbability := by
  rw [numericToOrig, rawToOrig_win, numericToRaw_win]

/-- Numeric coordinate board feasibility keeps the two local dimensions
literally fixed; there is no assumption of a pure state. -/
def NumericFixedSuccess (P : List Row) (hp : 0 < P.length) (D : ℕ) (a : ℝ) : Prop :=
  ∃ (R : DensityMatrix (Fin D × Fin D))
    (M : Fin P.length → POVM (Fin 8) (Fin D))
    (N : Fin (bound P) → POVM (Fin 2) (Fin D)),
      a ≤ (NativeHaltingLCSSpecification.FixedStrategy (numericGame P hp) D R M N).winProbability

include hL in
theorem fixedSuccess_iff_numeric (D : ℕ) (a : ℝ) :
    NativeHaltingLCSSpecification.FixedBoundedSuccess L D a ↔
      NumericFixedSuccess (rows L) (numeric_nonempty L) D a := by
  constructor
  · rintro ⟨_, R, M, N, h⟩
    let S := NativeHaltingLCSSpecification.FixedStrategy (orig L) D R M N
    let T := origToNumeric L hL S
    refine ⟨T.state, T.aliceMeasurement, T.bobMeasurement, ?_⟩
    change a ≤ T.winProbability
    rw [origToNumeric_win L hL S]
    exact h
  · rintro ⟨R, M, N, h⟩
    let S := NativeHaltingLCSSpecification.FixedStrategy (num L) D R M N
    let T := numericToOrig L hL S
    refine ⟨inferInstance, T.state, T.aliceMeasurement, T.bobMeasurement, ?_⟩
    change a ≤ T.winProbability
    rw [numericToOrig_win L hL S]
    exact h

include hL in
theorem boundedSuccess_iff_numeric (D : ℕ) (a : ℝ) :
    NativeHaltingLCSSpecification.BoundedSuccess L D a ↔
      NumericFixedSuccess (rows L) (numeric_nonempty L) D a :=
  (NativeHaltingLCSSpecification.boundedSuccess_iff_fixed L D a).trans
    (fixedSuccess_iff_numeric L hL D a)

end Transport

end HaltingLCS.NativeGridFeasibility.LiteralWire

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.rawWeight_eq
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.support_predicate_eq

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.origToNumeric_win
#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.numericToOrig_win

#print axioms HaltingLCS.NativeGridFeasibility.LiteralWire.boundedSuccess_iff_numeric
