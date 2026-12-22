module

public import Papers.LowTotalDegree.AffineSpaceSoundness
public import Papers.LowTotalDegree.DiagonalMixedUpper
public import Papers.LowTotalDegree.BCSHalting.SharpLine
import Mathlib.Tactic

/-! The affine subspace and diagonal line corollaries with the manuscript's exact constants. -/

@[expose] public section
namespace Papers.LowTotalDegree

open Cslib.Quantum Matrix EndToEnd BCSHalting
open scoped ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m k d : ℕ}

local notation "V" => Fin m → F

/-- Affine subspace soundness with the same sharp constant as the classical-input line theorem. -/
theorem AffineSpaces.flat_sharp_with_R {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R : ℝ} (hR : 1 ≤ R)
    (hClass : Classical (EndToEnd.code F m d) lineLaw R)
    (Alice : Finset V → POVM (V → F) ι) (Bob : V → POVM F κ)
    (hLegal : ∀ S, AffineSpaces.law F k m S ≠ 0 → ∀ g, ¬Legal (EndToEnd.code F m d) S g →
      (Alice S).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) (AffineSpaces.law F k m) Alice Bob
      (sharpBlockConstant R) (MixedBlock.loss ρ (AffineSpaces.law F k m) Alice Bob) :=
  sharp_block hρ hρ1 (MixedBlock.hyp_of_blockHyp (AffineSpaces.flatHyp hk hkm hq hR hClass))
    Alice Bob hLegal

/-- The unconditional affine subspace corollary on the original mixed state and spaces. -/
theorem AffineSpaces.flat_sharp_absolute {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (Alice : Finset V → POVM (V → F) ι) (Bob : V → POVM F κ)
    (hLegal : ∀ S, AffineSpaces.law F k m S ≠ 0 → ∀ g, ¬Legal (EndToEnd.code F m d) S g →
      (Alice S).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) (AffineSpaces.law F k m) Alice Bob
      (sharpBlockConstant 100) (MixedBlock.loss ρ (AffineSpaces.law F k m) Alice Bob) :=
  AffineSpaces.flat_sharp_with_R hρ hρ1 hk hkm (by omega) (by norm_num)
    (affine_line_classical_absolute (hk.trans hkm) hq) Alice Bob hLegal

/-- All five diagonal comparisons with the sharp classical-input line constant. -/
theorem DiagonalSampling.diagonal_sharp_with_R
    (St : DiagonalSampling.MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R δ : ℝ} (hR : 1 ≤ R)
    (hCl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * sharpBlockConstant R) * m * δ)) := by
  have hK : 0 ≤ sharpBlockConstant R := by unfold sharpBlockConstant; positivity
  refine DiagonalSampling.diagonal_mixed_upper_const St hm hq hK ?_ hLegal hLoss
  exact sharp_line_with_R hm hq R hR hCl St.pos_state St.trace_state St.aliceLine St.bobPoint

/-- The exact unconditional diagonal upper bound, including whole-line comparisons. -/
theorem DiagonalSampling.diagonal_sharp_absolute
    (St : DiagonalSampling.MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {δ : ℝ} (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * sharpBlockConstant 100) * m * δ)) :=
  DiagonalSampling.diagonal_sharp_with_R St hm (by omega) (by norm_num)
    (affine_line_classical_absolute hm hq) hLegal hLoss

/-- All five comparisons with the improved constant from the shorter consistency path. -/
theorem DiagonalSampling.diagonal_improved_with_R
    (St : DiagonalSampling.MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 2 * d + 1 ≤ Fintype.card F) {R δ : ℝ} (hR : 1 ≤ R)
    (hCl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((36 + 72 * sharpBlockConstant R) * m * δ)) := by
  have hK : 0 ≤ sharpBlockConstant R := by unfold sharpBlockConstant; positivity
  refine DiagonalSampling.diagonal_mixed_upper_improved St hm hq hK ?_ hLegal hLoss
  exact sharp_line_with_R hm hq R hR hCl St.pos_state St.trace_state St.aliceLine St.bobPoint

/-- The improved unconditional diagonal bound on the unchanged state and spaces. -/
theorem DiagonalSampling.diagonal_improved_absolute
    (St : DiagonalSampling.MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {δ : ℝ} (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((36 + 72 * sharpBlockConstant 100) * m * δ)) :=
  DiagonalSampling.diagonal_improved_with_R St hm (by omega) (by norm_num)
    (affine_line_classical_absolute hm hq) hLegal hLoss

end Papers.LowTotalDegree
