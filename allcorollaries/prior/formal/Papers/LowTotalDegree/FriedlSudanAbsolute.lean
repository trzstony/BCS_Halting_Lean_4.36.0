module

public import Papers.LowTotalDegree.FriedlSudanFinish
public import Papers.LowTotalDegree.FriedlSudanGeometry
public import Papers.LowTotalDegree.FriedlSudanOracleHalving
public import Papers.LowTotalDegree.MixedSeeded
import Mathlib.Tactic

/-! The section on affine lines with its external decoding input discharged. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Cslib.PCP Cslib.Quantum Matrix FriedlSudanProof
open scoped ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The bilinear-surface estimate supplies the actual geometric halving step. -/
theorem halving_of_large_field (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F) :
    HalvingStep F m d := by
  apply halving_of_oracle_disagreement hm
  intro f hsmall
  have heq : FriedlSudanSampling.avg (anchorError f (FriedlSudanOracle.fit d f)) =
      FriedlSudanSampling.avg (lineError f (FriedlSudanOracle.fit d f)) := by
    change FriedlSudanSampling.avg (fun p => TracialSignDecoding.mismatch
      ((FriedlSudanOracle.fit d f p).eval 0) (f p.1)) =
      FriedlSudanSampling.avg (fun p => FriedlSudanSampling.avg (FriedlSudanOracle.fitError d f p))
    simpa only [FriedlSudanOracle.fitError, zero_smul, add_zero] using
      FriedlSudanOracle.fitError_anchor_avg d f
  exact oracle_disagreement_le f (FriedlSudanOracle.fit d f) hq
    (FriedlSudanOracle.fit_degree d f) (FriedlSudanOracle.fit_minimal d f) heq hsmall

/-- Friedl–Sudan decoding with factor four for sufficiently large fields. -/
theorem friedl_sudan_absolute (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F) : FriedlSudan (code F m d) lineLaw :=
  friedlSudan_of_halving hm (by omega) (halving_of_large_field hm hq)

/-- Classical decoding with constant 100 for sufficiently large fields. -/
theorem affine_line_classical_absolute (hm : 1 ≤ m)
    (hq : 3200 * (d + 1) ≤ Fintype.card F) : Classical (code F m d) lineLaw 100 :=
  classical_of_friedl_sudan (code_nonempty d) (lineLaw_isPairLaw hm).nonneg
    (friedl_sudan_absolute hm hq)

/-- Linear quantum soundness for affine lines, with an absolute constant and no decoding
hypothesis. The recovered projectors act on the original local spaces. -/
theorem line_soundness_absolute (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (G : TwoProverGame (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F)
    (hG : IsBlockGame lineLaw G)
    (St : QuantumStrategy (Finset (Fin m → F)) (Fin m → F) ((Fin m → F) → F) F ι κ)
    (hSt : LegalStrategy (code F m d) lineLaw St) :
    ThreeBounds (code F m d) lineLaw St (blockConstant 100) (1 - G.quantumWinProb St) :=
  line_soundness F m d hm (by omega) 100 (by norm_num)
    (affine_line_classical_absolute hm hq) G hG ι κ St hSt

/-- The same unconditional guarantee for density operators on the original bipartite space. -/
theorem mixed_line_soundness_absolute (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬Legal (code F m d) b g → (Alice b).effect g = 0) :
    MixedBlock.ThreeBounds ρ (code F m d) lineLaw Alice Bob (blockConstant 100)
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  mixed_soundness_of_halving hm (by omega) (halving_of_large_field hm hq) hρ hρ1 Alice Bob hLegal

/-- The unconditional large-field bound also holds when averaged over a finite public seed. -/
theorem seeded_line_soundness_absolute {Seed : Type} [Fintype Seed]
    (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (w : Seed → ℝ) (hw : ∀ t, 0 ≤ w t) (ρ : Seed → Matrix (ι × κ) (ι × κ) ℂ)
    (hρ : ∀ t, (ρ t).PosSemidef) (hρ1 : ∀ t, (ρ t).trace = 1)
    (Alice : Seed → Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : Seed → (Fin m → F) → POVM F κ)
    (hLegal : ∀ t b, lineLaw b ≠ 0 → ∀ g, ¬Legal (code F m d) b g →
        (Alice t b).effect g = 0) :
    MixedBlock.SeededBounds (code F m d) lineLaw w ρ Alice Bob (blockConstant 100) :=
  MixedBlock.line_seeded F m d hm (by omega) 100 (by norm_num)
    (affine_line_classical_absolute hm hq) w hw ρ hρ hρ1 Alice Bob hLegal

end Papers.LowTotalDegree.EndToEnd
