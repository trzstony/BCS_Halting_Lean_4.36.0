module

public import Papers.LowTotalDegree.BCSHalting.MatrixMachineGap
public import Papers.LowTotalDegree.BCSHalting.MatrixMachineSerialization
import Mathlib.Tactic

/-! Conditional end-to-end verification of the actual machine compiler.
The uniform tracial nonhalting premise is isolated at the level of the
original ordinary presentation, before either game is constructed. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.MatrixMachineConditionalVerifier

open Turing MatrixMachineBase MatrixMachineWitness MatrixMachineGap MatrixMachineVerifier
open MatrixMachineSerialization BaseGame QuantumParallelRepetition HaltingCompiledGapOrdered
open HaltingGroupWitness SlofstraSixRows VerifierWireFormat RationalComparisonRows
open BaseRestrictionGap (U)

variable {Γ Λ K F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Fintype K] [DecidableEq K] [Encodable K]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

/-- The ordinary normalized unitary obstruction, on the original matrix words. -/
def TracialNo (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (d : ℚ) : Prop :=
  ∀ {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]
    (φ : FreeGroup (MatrixMachineWitness.Letter n) →* U k),
    (∀ i, hsDistance (φ (asFree (machineRelators n checks M input i))) 1 ≤ (d : ℝ)) →
      hsDistance (φ (asFree (markedWord n))) 1 < 1 / 2

set_option synthInstance.maxSize 384 in
/-- Value statement for the exact fixed-branch compiler output. -/
def FixedBound {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
    (D : Layout X V) (C g : ℚ) (hC : 0 < C) (hg : 0 < g) (p : ℝ) : Prop :=
  entangledValue (BaseToRevisedVerifier.output (F := F) D C g hC hg) ≤ p

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1024 in
/-- The executable fixed verifier table now takes an upstream word
tolerance, rather than taking a separately supplied base-game gap. -/
def machineRows {q : ℕ} (e : F ≃ Fin q) (T : TraceTable F)
    (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
    (M : TM0.Machine Γ Λ) (input : List Γ) (C d : ℚ) (hC : 0 < C) (hd : 0 < d) :
    List WireRow :=
  fixedRows e T n checks M input C (machineGap n checks M input d) hC
    (machineGap_pos n checks M input hd)

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 2300000 in
-- Supply the canonical vertex order before instantiating the verifier's repeated alphabets.
/-- One rational repetition coefficient works for every input. A halting input
has attainment 1 when the extra matrix identities hold exactly, and the
normalized tracial no-case implies the actual three-variable value ≤ 0.914. -/
theorem exists_uniform_fixed :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧
      ∀ (n : ℕ) (checks : K → Word (MatrixMachineWitness.Letter n))
        (M : TM0.Machine Γ Λ) (input : List Γ) (d : ℚ) (hd : 0 < d),
        let D := layout n checks M input
        let g := machineGap n checks M input d
        let hg := machineGap_pos n checks M input hd
        let _ := variableOrder n checks M input
        ((∀ i, value (letterValue n (FreeAlgebra.ι (ZMod 2))) (checks i) = 1) →
          (TM0.eval M input).Dom → FixedPerfect (F := F) D C g hC hg) ∧
        (TracialNo n checks M input d → FixedBound (F := F) D C g hC hg (914 / 1000)) := by
  obtain ⟨C, hC, hhalf, hSound⟩ := BaseToRevisedVerifier.exists_uniform_output_sound
  refine ⟨C, hC, hhalf, ?_⟩
  intro n checks M input d hd
  let D := layout n checks M input
  let g := machineGap n checks M input d
  let hg := machineGap_pos n checks M input hd
  let _ := variableOrder n checks M input
  refine ⟨halts_fixed_perfect (F := F) n checks M input C g hC hg, ?_⟩
  intro hNo
  have hbase := base_value_le_one_sub_machine_gap n checks M input d hd hNo
  have hgap (de : DecidableEq (MatrixMachineBase.Variable n (signedRelators n checks M input))) :
      (g : ℝ) ≤ 1 - entangledValue (@game _ _ _ _ de _ D) := by
    rw [Subsingleton.elim de (HaltingLinearCompiler.compiledVarDecidableEq
      (signedRelators n checks M input))]
    dsimp [D, g]
    linarith only [hbase]
  exact hSound (F := F) D g hg (hgap _)

end Papers.LowTotalDegree.BCSHalting.MatrixMachineConditionalVerifier
