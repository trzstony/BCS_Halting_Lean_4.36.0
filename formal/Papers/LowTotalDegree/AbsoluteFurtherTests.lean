module

public import Papers.LowTotalDegree.FriedlSudanAbsolute
public import Papers.LowTotalDegree.AffineSpaceSoundness
public import Papers.LowTotalDegree.OneBitAnswers
public import Papers.LowTotalDegree.DiagonalMixedUpper
import Mathlib.Tactic

/-! Absolute large-field forms of all three further test corollaries. -/

@[expose] public section

namespace Papers.LowTotalDegree

open Cslib.Quantum Matrix EndToEnd
open scoped ComplexOrder

variable {F ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m k d : ℕ}

local notation "V" => Fin m → F

/-- Uniform affine flats with an absolute constant and no external decoding premise. -/
theorem AffineSpaces.flat_soundness_absolute {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (Alice : Finset V → POVM (V → F) ι) (Bob : V → POVM F κ)
    (hLegal : ∀ S, AffineSpaces.law F k m S ≠ 0 → ∀ g, ¬Legal (EndToEnd.code F m d) S g →
      (Alice S).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) (AffineSpaces.law F k m) Alice Bob
      (blockConstant 100)
      (MixedBlock.loss ρ (AffineSpaces.law F k m) Alice Bob) := by
  have hp := AffineSpaces.law_isPairLaw (F := F) hk hkm
  exact AffineSpaces.flat_soundness_mixed hρ hρ1 hk hkm (by omega) (by norm_num)
    (affine_line_classical_absolute (hk.trans hkm) hq)
    (MixedBlock.canonicalGame hp) (MixedBlock.canonicalGame_isBlockGame hp) Alice Bob hLegal

/-- One-bit line answers with an absolute constant and no external decoding premise. -/
theorem OneBitAnswers.line_soundness_absolute {T : Type} [Fintype T]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (Alice : Finset V → POVM (V → F) ι) (Bob : V → T → POVM Bool κ)
    (hLegal : ∀ B, EndToEnd.lineLaw B ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) B g →
      (Alice B).effect g = 0)
    {p : T → ℝ} {tag : T → F → Bool} (hsign : OneBitAnswers.SignLaw p tag) :
    OneBitAnswers.BitBounds ρ (EndToEnd.code F m d) EndToEnd.lineLaw p tag Alice Bob
      (12 * EndToEnd.blockConstant 100 + 9)
      (OneBitAnswers.bitLoss ρ EndToEnd.lineLaw p tag Alice Bob) :=
  OneBitAnswers.line_soundness hρ hρ1 F m d hm (by omega) 100 (by norm_num)
    (affine_line_classical_absolute hm hq) Alice Bob hLegal hsign

/-- Diagonal sampling with an absolute linear constant and all five original experiments. -/
theorem DiagonalSampling.diagonal_mixed_upper_absolute
    (St : DiagonalSampling.MixedStrategy F m ι κ) (hm : 0 < m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {δ : ℝ} (hLegal : St.Legal d) (hLoss : St.loss ≤ δ) :
    St.FiveBounds d (min 1 ((72 + 252 * blockConstant 100) * m * δ)) :=
  DiagonalSampling.diagonal_mixed_upper St hm (by omega) (by norm_num)
    (affine_line_classical_absolute hm hq) hLegal hLoss

end Papers.LowTotalDegree
