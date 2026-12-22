module

public import Papers.LowTotalDegree.BCSHalting.SharpBlock
public import Papers.LowTotalDegree.RevisedTensor.LineLabels
public import Papers.LowTotalDegree.FriedlSudanAbsolute
import Mathlib.Tactic

/-! Absolute and classical-input soundness for the BCS Halting line test. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor Cslib.PCP Cslib.Quantum EndToEnd
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

local notation "D" => Matrix (ι × κ) (ι × κ) ℂ

open scoped Classical in
theorem classical_le {X A : Type} [Fintype X] [DecidableEq A]
    {code : Finset (X → A)} {μ : Finset X → ℝ} {R R' : ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hR : R ≤ R') (hc : EndToEnd.Classical code μ R) :
    EndToEnd.Classical code μ R' := by
  intro g hg f
  obtain ⟨p, hp, he⟩ := hc g hg f
  exact ⟨p, hp, he.trans (mul_le_mul_of_nonneg_right hR
    (sum_nonneg fun s _ => mul_nonneg (hμ s) (by positivity)))⟩

/-- The exact constant of the manuscript when the classical decoding bound uses (R ≥ 1). -/
theorem sharp_line_with_R (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (R : ℝ) (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice b).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) lineLaw Alice Bob (sharpBlockConstant R)
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  sharp_block hρ hρ1 (MixedBlock.hyp_of_blockHyp (lineHyp hm hq hR hcl)) Alice Bob hLegal

/-- Classical-input part of the line theorem. Normalizing the classical constant to at least one
avoids imposing any extra hypothesis on its stated value. -/
theorem sharp_line_classical (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (R : ℝ) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice b).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) lineLaw Alice Bob (sharpBlockConstant (max 1 R))
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  sharp_line_with_R hm hq (max 1 R) (le_max_left _ _)
    (classical_le (lineLaw_isPairLaw hm).nonneg (le_max_right _ _) hcl) hρ hρ1 Alice Bob hLegal

/-- Unconditional part of the line theorem, over every finite field and on the original state. -/
theorem sharp_line_absolute (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    {ρ : D} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (Alice : Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : (Fin m → F) → POVM F κ)
    (hLegal : ∀ b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice b).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) lineLaw Alice Bob (sharpBlockConstant 100)
      (MixedBlock.loss ρ lineLaw Alice Bob) :=
  sharp_line_with_R hm (by omega) 100 (by norm_num)
    (affine_line_classical_absolute hm hq) hρ hρ1 Alice Bob hLegal

variable {Seed : Type} [Fintype Seed]

/-- The classical-input theorem with a retained finite shared seed. -/
theorem sharp_line_classical_seeded (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (R : ℝ) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    (w : Seed → ℝ) (hw : ∀ t, 0 ≤ w t) (ρ : Seed → D)
    (hρ : ∀ t, (ρ t).PosSemidef) (hρ1 : ∀ t, (ρ t).trace = 1)
    (Alice : Seed → Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : Seed → (Fin m → F) → POVM F κ)
    (hLegal : ∀ t b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice t b).effect g = 0) :
    MixedBlock.SeededBounds (EndToEnd.code F m d) lineLaw w ρ Alice Bob
      (sharpBlockConstant (max 1 R)) :=
  MixedBlock.seeded_of_pointwise hw fun t =>
    sharp_line_classical hm hq R hcl (hρ t) (hρ1 t) (Alice t) (Bob t) (hLegal t)

/-- The unconditional theorem with a retained finite shared seed. -/
theorem sharp_line_absolute_seeded (hm : 1 ≤ m) (hq : 3200 * (d + 1) ≤ Fintype.card F)
    (w : Seed → ℝ) (hw : ∀ t, 0 ≤ w t) (ρ : Seed → D)
    (hρ : ∀ t, (ρ t).PosSemidef) (hρ1 : ∀ t, (ρ t).trace = 1)
    (Alice : Seed → Finset (Fin m → F) → POVM ((Fin m → F) → F) ι)
    (Bob : Seed → (Fin m → F) → POVM F κ)
    (hLegal : ∀ t b, lineLaw b ≠ 0 → ∀ g, ¬EndToEnd.Legal (EndToEnd.code F m d) b g →
      (Alice t b).effect g = 0) :
    MixedBlock.SeededBounds (EndToEnd.code F m d) lineLaw w ρ Alice Bob (sharpBlockConstant 100) :=
  MixedBlock.seeded_of_pointwise hw fun t =>
    sharp_line_absolute hm hq (hρ t) (hρ1 t) (Alice t) (Bob t) (hLegal t)

end Papers.LowTotalDegree.BCSHalting
