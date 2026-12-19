module

public import Papers.LowTotalDegree.TupleLineExperiment
import Mathlib.Tactic

/-! The exact first-coordinate slice of the simultaneous individual-degree test.
The slice keeps Alice's diagonal and Bob's point, and extracts total degree before
the separate axis constraints are used. -/

@[expose] public section

namespace Papers.LowTotalDegree.Tuple

open Finset EndToEnd Matrix Cslib.Quantum BCSHalting
open scoped ComplexOrder

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {m d : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Pt" => (Fin m → F)
local notation "Sym" => (I → F)
local notation "Density" => Matrix (ι × κ) (ι × κ) ℂ

/-- Two independent uniform question types and a uniform axis coordinate give
one selected branch weight (1/(9m)). Number the question types point, axis,
diagonal in that order. -/
theorem diagonal_first_branch {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (reject : Fin m × Fin 3 × Fin 3 → ℝ) (hn : ∀ t, 0 ≤ reject t)
    (hd : (∑ t, reject t) / (9 * (m : ℝ)) ≤ δ) :
    reject (⟨0, hm⟩, 2, 0) ≤ 9 * (m : ℝ) * δ := by
  have hpos : (0 : ℝ) < 9 * (m : ℝ) := by positivity
  have hsum : reject (⟨0, hm⟩, 2, 0) ≤ ∑ t, reject t :=
    single_le_sum (fun t _ => hn t) (mem_univ _)
  exact hsum.trans (by simpa only [mul_comm] using (div_le_iff₀ hpos).mp hd)

/-- The first extraction step of simultaneous individual-degree soundness gives
total degree (D), with coefficient (18K_{6R}m). This statement makes no use
of the axis-condition comparison that follows this step. -/
theorem simultaneous_diagonal_total_degree (hm : 1 ≤ m) (hq : 2 * d + 1 ≤ Fintype.card F)
    {R δ : ℝ} (hR : 1 ≤ R) (hcl : EndToEnd.Classical (EndToEnd.code F m d) lineLaw R)
    {ρ : Density} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Finset Pt → Pt → POVM (Pt → Sym) ι) (B : Pt → POVM Sym κ)
    (hM : ∀ s v, v ∈ lineDirs s → ∀ g, ¬Legal (tupleCode F I m d) s g →
      (M s v).effect g = 0)
    (reject : Fin m × Fin 3 × Fin 3 → ℝ) (hn : ∀ t, 0 ≤ reject t)
    (hd : (∑ t, reject t) / (9 * (m : ℝ)) ≤ δ)
    (hbranch : labeledLineLoss ρ M B ≤ reject (⟨0, hm⟩, 2, 0)) :
    MixedBlock.ThreeBounds ρ (tupleCode F I m d) lineLaw (averageDirections M) B
      (sharpBlockConstant (6 * R)) (18 * (m : ℝ) * δ) := by
  obtain ⟨P, Q, hp, hq', hpL, hqL, h₁, h₂, h₃⟩ :=
    simultaneous_labeled_total_degree hm hq hR hcl hρ hρ1 M B hM
  have ht := hbranch.trans (diagonal_first_branch hm reject hn hd)
  have hK : 0 ≤ sharpBlockConstant (6 * R) := by
    unfold sharpBlockConstant
    have ht' : 0 ≤ (2 : ℝ) ^ 122 := by positivity
    have hh : 0 ≤ (1 + 6 * R) * (2 : ℝ) ^ 122 := mul_nonneg (by linarith) ht'
    linarith
  have hh := mul_le_mul_of_nonneg_left (show 2 * labeledLineLoss ρ M B ≤ 18 * (m : ℝ) * δ
    by linarith) hK
  exact ⟨P, Q, hp, hq', hpL, hqL, h₁.trans hh, h₂.trans hh, h₃.trans hh⟩

end Papers.LowTotalDegree.Tuple
