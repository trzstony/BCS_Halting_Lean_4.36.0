module

public import Papers.LowTotalDegree.BCSHalting.PrecisionTupleObstruction
import Mathlib.Tactic

/-! The actual growing-data compiler connects to the fixed 0.914 verifier
once the manuscript's uniform no-case cutoff is established. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionFixedVerifier

open Turing MatrixMachineBase MatrixMachineWitness MatrixMachineGap MatrixMachineVerifier
open MatrixMachineConditionalVerifier PrecisionMachineChecks PrecisionTupleObstruction
open PrecisionFiniteCompiler
open BaseGame QuantumParallelRepetition SlofstraSixRows
open HaltingGroupWitness (value)
open BaseRestrictionGap (U)

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

/-- The manuscript's outstanding uniform statement on these exact compiled
relators, stated before either nonlocal game is constructed. -/
def UniformCutoff (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ) : Prop :=
  ∃ k₀, ∀ k ≥ k₀, ∀ (hk : 0 < k) (u : List Γ), ¬ (TM0.eval M u).Dom →
    ∀ {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (U₀ : Letter (n + 1) → U m),
      TuplePasses n k hk h M u U₀ → hsDistance (value U₀ (markedWord (n + 1))) 1 < 1 / 2

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 2400000 in
-- Elaborate the finite field, repeated alphabets and dependent row layout.
theorem exists_compiled_fixed (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n h M) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      ∀ u : List Γ,
        let c := checks n k hk h M u
        let D := layout (n + 1) c M u
        let d := (machineOutput n k hk h M u).2
        let g := machineGap (n + 1) c M u d
        let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
        let _ := variableOrder (n + 1) c M u
        ((TM0.eval M u).Dom → FixedPerfect (F := F) D C g hC hg) ∧
        (¬ (TM0.eval M u).Dom → FixedBound (F := F) D C g hC hg (914 / 1000)) := by
  obtain ⟨k₀, hk₀⟩ := hCut
  let k := max 4 k₀
  have hk : 0 < k := (show 0 < (4 : ℕ) by decide).trans_le (le_max_left 4 k₀)
  obtain ⟨C, hC, hhalf, hSound⟩ := BaseToRevisedVerifier.exists_uniform_output_sound
  refine ⟨C, hC, hhalf, k, hk, ?_⟩
  intro u
  let c := checks n k hk h M u
  let D := layout (n + 1) c M u
  let d := (machineOutput n k hk h M u).2
  let g := machineGap (n + 1) c M u d
  let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
  let _ := variableOrder (n + 1) c M u
  refine ⟨halts_fixed_perfect (F := F) (n + 1) c M u C g hC hg (checks_true n k hk h M u), ?_⟩
  intro hNo
  have hbase := PrecisionTupleObstruction.base_value_le n k hk h M u
    (hk₀ k (le_max_right 4 k₀) hk u hNo)
  have hgap (de : DecidableEq (MatrixMachineBase.Variable (n + 1) (signedRelators (n + 1) c M u))) :
      (g : ℝ) ≤ 1 - entangledValue (@game _ _ _ _ de _ D) := by
    rw [Subsingleton.elim de (HaltingLinearCompiler.compiledVarDecidableEq
      (signedRelators (n + 1) c M u))]
    dsimp [D, g, d, c]
    linarith only [hbase]
  exact hSound (F := F) D g hg (hgap _)

end Papers.LowTotalDegree.BCSHalting.PrecisionFixedVerifier
