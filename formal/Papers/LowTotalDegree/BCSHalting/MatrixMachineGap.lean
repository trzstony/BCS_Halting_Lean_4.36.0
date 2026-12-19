module

public import Papers.LowTotalDegree.BCSHalting.BaseSolutionRepresentation
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineBase
import Mathlib.Tactic

/-! The executable gap and positive solution-group representation for
the concrete machine's actual signed-word base layout. The single outstanding
soundness input is the uniform normalized tracial obstruction. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineGap

open Turing MatrixMachineWitness MatrixMachineBase HaltingGroupWitness
open BaseGame QuantumParallelRepetition HaltingCompiledGapOrdered BaseSolutionPresentationOrdered
open SlofstraSixRows
open BaseRestrictionGap (U)

variable {Γ Λ K : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Fintype K] [DecidableEq K] [Encodable K]

set_option maxSynthPendingDepth 32 in
/-- Exact rational gap returned by the machine's base-game compiler. -/
def machineGap (n : ℕ) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (d : ℚ) : ℚ :=
  computedGap (machineRelators n checks M input) (markedWord n) d

set_option maxSynthPendingDepth 32 in
theorem machineGap_pos (n : ℕ) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) {d : ℚ} (hd : 0 < d) :
    0 < machineGap n checks M input d :=
  computedGap_pos (machineRelators n checks M input) (markedWord n) hd

set_option maxSynthPendingDepth 32 in
theorem machineGap_le_one (n : ℕ) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) {d : ℚ} (hd : 0 < d) :
    (machineGap n checks M input d : ℝ) ≤ 1 :=
  computedGap_le_one (machineRelators n checks M input) (markedWord n) hd

set_option maxSynthPendingDepth 32 in
set_option maxHeartbeats 2200000 in
-- Both dependent named-variable layers are instantiated for the actual machine layout.
/-- Exact soundness bound for the same base layout as positive verification,
without reducing the signed word syntax or changing any incidence. -/
theorem base_value_le_one_sub_machine_gap (n : ℕ) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (d : ℚ) (hd : 0 < d)
    (hNo : ∀ {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]
      (φ : FreeGroup (Letter n) →* U k),
      (∀ i, hsDistance (φ (asFree (machineRelators n checks M input i))) 1 ≤ (d : ℝ)) →
        hsDistance (φ (asFree (markedWord n))) 1 < 1 / 2) :
    entangledValue (game (layout n checks M input)) ≤ 1 - (machineGap n checks M input d : ℝ) :=
  value_le_one_sub_computedGap (machineRelators n checks M input) (markedWord n) d hd hNo

set_option maxSynthPendingDepth 32 in
set_option maxHeartbeats 2200000 in
-- Resolve the compiled dependent layout and reindex the exact yes-case witness.
omit [Fintype K] [Encodable K] in
/-- A halting input yields a representation of the actual solution quotient
with the distinguished generator exactly minus identity. -/
theorem halts_solution_representation (n : ℕ) (checks : K → Word (Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ)
    (hChecks : ∀ i, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks i) = 1)
    (hhalt : (TM0.eval M input).Dom) :
    let O := ordered (machineRelators n checks M input) (markedWord n)
    ∃ m : ℕ, 0 < m ∧ ∃ π : SolutionGroup O →* U (Fin m), π (q O (J _)) = -1 := by
  obtain ⟨m, hm, ⟨S⟩⟩ := halts_has_operatorSolution n checks M input hChecks hhalt
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let O := ordered (machineRelators n checks M input) (markedWord n)
  exact ⟨m, hm, BaseSolutionRepresentation.representation O S,
    BaseSolutionRepresentation.representation_J O S⟩

end Papers.LowTotalDegree.BCSHalting.MatrixMachineGap
