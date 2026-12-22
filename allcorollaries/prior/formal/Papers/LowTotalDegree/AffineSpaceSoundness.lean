module

public import Papers.LowTotalDegree.AffineSpacePolynomials
public import Papers.LowTotalDegree.AffineLineSimulation
public import Papers.LowTotalDegree.MixedBlockSoundness
public import Papers.LowTotalDegree.BlockAssembly
import Mathlib.Tactic

/-! Uniform affine subspaces, revised tensor-stability Section 7. -/

@[expose] public section

namespace Papers.LowTotalDegree.AffineSpaces

open Matrix Finset EndToEnd Cslib.PCP Cslib.Quantum
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {k m d : ℕ} {R : ℝ}

local notation "V" j => (Fin j → F)

/-- The k-flat test meets the block hypotheses with the line test's same classical constant. -/
theorem flatHyp (hk : 1 ≤ k) (hkm : k ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (hR : 1 ≤ R) (hClass : Classical (EndToEnd.code F m d) lineLaw R) :
    BlockHyp (EndToEnd.code F m d) (law F k m) (chiLine F d) R := by
  have hq' : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast two_le_card_F (F := F)
  refine ⟨law_isPairLaw hk hkm, code_nonempty d, div_nonneg (Nat.cast_nonneg _) (by linarith),
    chi_le_half hq, ?_, hR, classical_from_lines hk hkm (by linarith) hClass⟩
  intro S hS g h hg hh hne
  have hs : S ∈ flats F k m := by by_contra h; simp [law, h] at hS
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a,L,hL,rfl⟩ := mem_flats.mp hs
  exact flat_agree_chiLine hL hg hh hne

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The three original-space error bounds for a uniform affine k-flat strategy. -/
theorem flat_soundness (hk : 1 ≤ k) (hkm : k ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (hR : 1 ≤ R) (hClass : Classical (EndToEnd.code F m d) lineLaw R)
    (G : TwoProverGame (Finset (V m)) (V m) ((V m) → F) F) (hG : IsBlockGame (law F k m) G)
    (St : QuantumStrategy (Finset (V m)) (V m) ((V m) → F) F ι κ)
    (hSt : LegalStrategy (EndToEnd.code F m d) (law F k m) St) :
    EndToEnd.ThreeBounds (EndToEnd.code F m d) (law F k m) St (blockConstant R)
      (1 - G.quantumWinProb St) :=
  EndToEnd.block (V m) F (EndToEnd.code F m d) _ _ _ (flatHyp hk hkm hq hR hClass) G hG ι κ St hSt

/-- Uniform affine-flat soundness also holds for density matrices, with the identical constant. -/
theorem flat_soundness_mixed {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hk : 1 ≤ k) (hkm : k ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    (hR : 1 ≤ R) (hClass : Classical (EndToEnd.code F m d) lineLaw R)
    (G : TwoProverGame (Finset (V m)) (V m) ((V m) → F) F) (hG : IsBlockGame (law F k m) G)
    (Alice : Finset (V m) → POVM ((V m) → F) ι) (Bob : (V m) → POVM F κ)
    (hSt : ∀ S, law F k m S ≠ 0 → ∀ g, ¬Legal (EndToEnd.code F m d) S g →
      (Alice S).effect g = 0) :
    MixedBlock.ThreeBounds ρ (EndToEnd.code F m d) (law F k m) Alice Bob (blockConstant R)
      (MixedBlock.loss ρ (law F k m) Alice Bob) :=
  MixedBlock.block hρ hρ1 (MixedBlock.hyp_of_blockHyp (flatHyp hk hkm hq hR hClass))
    G hG Alice Bob hSt

end Papers.LowTotalDegree.AffineSpaces
