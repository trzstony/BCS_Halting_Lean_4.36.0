module

public import Papers.LowTotalDegree.BCSHalting.PrecisionFixedVerifier
import Mathlib.Tactic

/-! The same existing machine layout, at every fixed threshold above
p-star, retains the exact Section 6 compilation and uniform-cutoff premise. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.PrecisionAdjustableVerifier

open Turing MatrixMachineBase MatrixMachineGap MatrixMachineVerifier
open PrecisionMachineChecks PrecisionFixedVerifier PrecisionTupleObstruction
open PrecisionFiniteCompiler ComparisonAdjustableGap
open BaseGame QuantumParallelRepetition

variable {Γ Λ F : Type} [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
  [Fintype Γ] [Fintype Λ] [Encodable Γ] [Encodable Λ]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [CharP F 2]

theorem threshold_lt_one : threshold < 1 := by
  have h : root < 1 := by
    by_contra! hn
    have hp := poly_root
    unfold poly at hp
    have hm := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ root + 1 by linarith)
    nlinarith only [hn, hp, hm]
  unfold threshold
  linarith

set_option synthInstance.maxSize 384 in
/-- Value bound for the exact adjustable-coefficient repeated game. -/
def AdjustableBound {X V : Type} [Fintype X] [Fintype V] [LinearOrder V] [Nonempty X]
    (D : Layout X V) (C cap g α : ℚ) (hC : 0 < C) (hcap : 0 < cap)
    (hg : 0 < g) (hα : 0 < α) (hα₁ : α < 1) (target : ℝ) : Prop :=
  entangledValue (AdjustableVerifierRepetition.output (F := F) D C cap g α hC hcap hg hα hα₁) ≤
    target

set_option maxSynthPendingDepth 32 in
set_option synthInstance.maxSize 1400 in
set_option maxHeartbeats 2400000 in
-- Elaborate the finite field, repeated alphabets and dependent row layout.
theorem exists_compiled_adjustable (n : ℕ) (h : Bounds n) (M : TM0.Machine Γ Λ)
    (hCut : UniformCutoff n h M) (target : ℝ) (ht : threshold < target) :
    ∃ C α cap : ℚ, ∃ (hC : 0 < C) (hcap : 0 < cap) (hα : 0 < α) (hα₁ : α < 1),
      ∃ k, ∃ hk : 0 < k, ∀ u : List Γ,
        let c := checks n k hk h M u
        let D := layout (n + 1) c M u
        let d := (machineOutput n k hk h M u).2
        let g := machineGap (n + 1) c M u d
        let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
        let _ := variableOrder (n + 1) c M u
        ((TM0.eval M u).Dom → AdjustablePerfect (F := F) D C cap g α hC hcap hg hα hα₁) ∧
        (¬ (TM0.eval M u).Dom → AdjustableBound (F := F) D C cap g α hC hcap hg hα hα₁ target) := by
  obtain ⟨k₀, hk₀⟩ := hCut
  let k := max 4 k₀
  have hk : 0 < k := (show 0 < (4 : ℕ) by decide).trans_le (le_max_left 4 k₀)
  let t := min target ((threshold + 1) / 2)
  have ht' : threshold < t := lt_min ht (by linarith only [threshold_lt_one])
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by linarith only [threshold_lt_one])
  obtain ⟨C, _, α, cap, hC, hcap, hα, hα₁, _, hSound⟩ :=
    AdjustableVerifierRepetition.exists_uniform_adjustable_output_sound t ht' ht₁
  refine ⟨C, α, cap, hC, hcap, hα, hα₁, k, hk, ?_⟩
  intro u
  let c := checks n k hk h M u
  let D := layout (n + 1) c M u
  let d := (machineOutput n k hk h M u).2
  let g := machineGap (n + 1) c M u d
  let hg := machineGap_pos (n + 1) c M u (tolerance_pos n k hk h M u)
  let _ := variableOrder (n + 1) c M u
  refine ⟨halts_adjustable_perfect (F := F) (n + 1) c M u C cap g α hC hcap hg hα hα₁
    (checks_true n k hk h M u), ?_⟩
  intro hNo
  have hbase := PrecisionTupleObstruction.base_value_le n k hk h M u
    (hk₀ k (le_max_right 4 k₀) hk u hNo)
  have hgap (de : DecidableEq (MatrixMachineBase.Variable (n + 1) (signedRelators (n + 1) c M u))) :
      (g : ℝ) ≤ 1 - entangledValue (@game _ _ _ _ de _ D) := by
    rw [Subsingleton.elim de (HaltingLinearCompiler.compiledVarDecidableEq
      (signedRelators (n + 1) c M u))]
    dsimp [D, g, d, c]
    linarith only [hbase]
  exact (hSound (F := F) D g hg (hgap _)).trans (min_le_left _ _)

end Papers.LowTotalDegree.BCSHalting.PrecisionAdjustableVerifier
