module

public import Papers.LowTotalDegree.BCSHalting.EJPrecisionBounds
public import Papers.LowTotalDegree.BCSHalting.PrecisionAdjustableVerifier
import Mathlib.Tactic

/-! Specialize the machine compilation and both verifier endpoints to explicit
spectral search coefficients. The spectral step is unconditional; only the
stated uniform no-case cutoff remains a premise of the two verifier theorems. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.EJPrecisionVerifier

open Turing MatrixMachineBase MatrixMachineWitness MatrixMachineGap MatrixMachineVerifier
open PrecisionMachineChecks PrecisionFiniteCompiler PrecisionFixedVerifier
open PrecisionAdjustableVerifier
open PrecisionCanonicalWords TableauPeriodicAlgebra MatrixMachineConditionalVerifier
open ComparisonAdjustableGap
open BaseGame QuantumParallelRepetition

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

/-- Compile the exact finite check list and positive tolerance, without any
input displacement hypothesis or search certificate. -/
def compile (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) : Run (n + 1) :=
  machineOutput n k hk (EJPrecisionBounds.bounds n) M u

theorem compile_valid (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ) (u : List Γ) :
    0 < (compile n k hk M u).2 ∧ ∀ w ∈ (compile n k hk M u).1, actual (n + 1) w = 1 :=
  ⟨output_positive hk _ _, output_checks_true n k hk (equationsOf M u) FourRelatorCompiler.witness
    (EJPrecisionBounds.bounds n)⟩

theorem halts_base_perfect (n k : ℕ) (hk : 0 < k) (M : TM0.Machine Γ Λ)
    (u : List Γ) (hhalt : (TM0.eval M u).Dom) :
    ∃ T : Strategy (game (layout (n + 1) (checks n k hk (EJPrecisionBounds.bounds n) M u) M u)),
      T.winProbability = 1 :=
  PrecisionMachineChecks.halts_base_perfect n k hk (EJPrecisionBounds.bounds n) M u hhalt

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 2400000 in
-- Elaborate the finite field, repeated alphabets and dependent row layout.
theorem compiled_fixed_of_cutoff (n : ℕ) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) M) :
    ∃ C : ℚ, ∃ hC : 0 < C, (C : ℝ) ≤ 1 / 2 ∧ ∃ k, ∃ hk : 0 < k,
      ∀ u : List Γ,
        let h := EJPrecisionBounds.bounds n
        let c := checks n k hk h M u
        let D := layout (n + 1) c M u
        let g := machineGap (n + 1) c M u (compile n k hk M u).2
        let hg := machineGap_pos (n + 1) c M u (compile_valid n k hk M u).1
        let _ := variableOrder (n + 1) c M u
        ((TM0.eval M u).Dom → FixedPerfect (F := F) D C g hC hg) ∧
        (¬ (TM0.eval M u).Dom → FixedBound (F := F) D C g hC hg (914 / 1000)) :=
  exists_compiled_fixed (F := F) n (EJPrecisionBounds.bounds n) M hCut

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 2400000 in
-- Elaborate the finite field, repeated alphabets and dependent row layout.
theorem compiled_adjustable_of_cutoff (n : ℕ) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n (EJPrecisionBounds.bounds n) M) (target : ℝ)
    (ht : threshold < target) :
    ∃ C α cap : ℚ, ∃ (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1),
      ∃ k, ∃ hk : 0 < k, ∀ u : List Γ,
        let h := EJPrecisionBounds.bounds n
        let c := checks n k hk h M u
        let D := layout (n + 1) c M u
        let g := machineGap (n + 1) c M u (compile n k hk M u).2
        let hg := machineGap_pos (n + 1) c M u (compile_valid n k hk M u).1
        let _ := variableOrder (n + 1) c M u
        ((TM0.eval M u).Dom → AdjustablePerfect (F := F) D C cap g α hC hcap hg hα hα₁) ∧
        (¬ (TM0.eval M u).Dom →
          AdjustableBound (F := F) D C cap g α hC hcap hg hα hα₁ target) :=
  exists_compiled_adjustable (F := F) n (EJPrecisionBounds.bounds n) M hCut target ht

end Papers.LowTotalDegree.BCSHalting.EJPrecisionVerifier
