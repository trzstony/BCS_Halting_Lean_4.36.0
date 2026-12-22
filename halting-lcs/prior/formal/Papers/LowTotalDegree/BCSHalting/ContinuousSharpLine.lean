module

public import Papers.LowTotalDegree.BCSHalting.ContinuousSharpBlock
public import Papers.LowTotalDegree.BCSHalting.SharpLine
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset Cslib.Quantum MeasureTheory EndToEnd
open scoped ComplexOrder

variable {N M F : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
  [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "X" => (Fin m → F)
local notation "D" => Matrix (N × M) (N × M) ℂ

theorem sharp_line_absolute_integrated {Seed : Type*} [MeasurableSpace Seed]
    (ν : Measure Seed) [IsProbabilityMeasure ν] (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (ρ : Seed → D) (hρ : ∀ t, (ρ t).PosSemidef) (hρ₁ : ∀ t, (ρ t).trace = 1)
    (A : Seed → Finset X → POVM (X → F) N) (B : Seed → X → POVM F M)
    (hA : Measurable (fun t b => (A t b).effect)) (hB : Measurable (fun t x => (B t x).effect))
    (hρm : Measurable ρ)
    (hLegal : ∀ t b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (A t b).effect g = 0) :
    ∃ P : Seed → DecoderPair N M (X → F), Measurable P ∧
      (∀ t, (P t).1 ∈ supportedProjectors N (EndToEnd.code F m d) ∧
        (P t).2 ∈ supportedProjectors M (EndToEnd.code F m d)) ∧
      let δ := ∫ t, MixedBlock.loss (ρ t) lineLaw (A t) (B t) ∂ν
      (∫ t, rawDecodeLeft (ρ t) (P t).1 (fun x => (B t x).effect) ∂ν) ≤
        sharpBlockConstant 100 * δ ∧
      (∫ t, rawDecodeAgree (ρ t) (P t).1 (P t).2 ∂ν) ≤ sharpBlockConstant 100 * δ ∧
      (∫ t, rawDecodeWhole (ρ t) lineLaw (fun b => (A t b).effect) (P t).2 ∂ν) ≤
        sharpBlockConstant 100 * δ :=
  sharp_block_integrated ν
    (MixedBlock.hyp_of_blockHyp
      (lineHyp hm (by omega : 2 * d + 1 ≤ Fintype.card F) (by norm_num : (1 : ℝ) ≤ 100)
        (affine_line_classical_absolute hm hq)))
    ρ hρ hρ₁ A B hA hB hρm hLegal

end Papers.LowTotalDegree.BCSHalting
