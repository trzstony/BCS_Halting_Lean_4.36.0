module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineBase
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineCodeOrder
public import Papers.LowTotalDegree.BCSHalting.AdjustableVerifierRepetition
import Mathlib.Tactic

/-! Completion of the yes-case from an actual machine input to the
three-branch verifier. The finite identity tests are parameters: the proof
does not assume these tests have the required nonhalting soundness. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier

open Turing MatrixMachineBase MatrixMachineWitness HaltingGroupWitness
open QuantumParallelRepetition

variable {Γ Λ K F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Fintype K] [DecidableEq K] [Encodable K]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

def manuscriptRankOffset : ℕ := 10 ^ 12 - 3

theorem manuscriptRankOffset_rank : manuscriptRankOffset + 3 = 10 ^ 12 := by decide

set_option maxSynthPendingDepth 32 in
@[instance_reducible]
def variableOrder (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) :
    LinearOrder (MatrixMachineBase.Variable n (signedRelators n checks M input)) :=
  MatrixMachineCodeOrder.codeOrder (signedRelators n checks M input)

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
noncomputable abbrev fixedVerifier (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) :=
  let _ := variableOrder n checks M input
  BaseToRevisedVerifier.output (F := F) (layout n checks M input) C g hC hg

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
noncomputable abbrev adjustableVerifier (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) :=
  let _ := variableOrder n checks M input
  AdjustableVerifierRepetition.output (F := F) (layout n checks M input)
    C cap g α hC hcap hg hα hα₁

section PerfectPredicate

variable {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]

set_option synthInstance.maxSize 384 in
/-- Attained perfection of the actual fixed-coefficient output game. -/
def FixedPerfect (D : BaseGame.Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) : Prop :=
  ∃ T : Strategy (BaseToRevisedVerifier.output (F := F) D C g hC hg), T.winProbability = 1

set_option synthInstance.maxSize 384 in
/-- Attained perfection of the actual adjustable-coefficient output game. -/
def AdjustablePerfect (D : BaseGame.Layout X V) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) : Prop :=
  ∃ T : Strategy (AdjustableVerifierRepetition.output (F := F) D C cap g α hC hcap hg hα hα₁),
    T.winProbability = 1

end PerfectPredicate

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 384 in
theorem halts_fixed_perfect (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C g : ℚ) (hC : 0 < C) (hg : 0 < g)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    let _ := variableOrder n checks M input
    FixedPerfect (F := F) (layout n checks M input) C g hC hg := by
  let _ := variableOrder n checks M input
  obtain ⟨m, hm, ⟨S⟩⟩ := halts_has_operatorSolution n checks M input hChecks hhalt
  exact BaseToRevisedVerifier.output_perfect (layout n checks M input) C g hC hg hm S

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 384 in
theorem halts_adjustable_perfect (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C cap g α : ℚ)
    (hC : 0 < C) (hcap : 0 < cap) (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1)
    (hChecks : ∀ k, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks k) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    let _ := variableOrder n checks M input
    AdjustablePerfect (F := F) (layout n checks M input) C cap g α hC hcap hg hα hα₁ := by
  let _ := variableOrder n checks M input
  obtain ⟨m, hm, ⟨S⟩⟩ := halts_has_operatorSolution n checks M input hChecks hhalt
  exact AdjustableVerifierRepetition.output_perfect (layout n checks M input)
    C cap g α hC hcap hg hα hα₁ hm S

end Papers.LowTotalDegree.BCSHalting.MatrixMachineVerifier
