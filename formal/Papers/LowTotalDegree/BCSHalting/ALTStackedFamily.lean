module

public import Papers.LowTotalDegree.BCSHalting.ALTProjectionTrace
public import Papers.LowTotalDegree.Round
import Mathlib.Tactic

/-! The actual finite sum of the ranges of an arbitrary family of
projections, with the Gram matrix and exact dimension budget. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTStackedFamily

open Matrix Round ALTNormalizedCoarea
open scoped MatrixOrder ComplexOrder

variable {n j : Type} [Fintype n] [DecidableEq n] [Fintype j]

local notation "Mat" => Matrix n n ℂ

def columnStack {r : j → ℕ} (W : ∀ i, Matrix n (Fin (r i)) ℂ) :
    Matrix n (Σ i, Fin (r i)) ℂ := fun u v => W v.1 u v.2

omit [Fintype n] [DecidableEq n] in
theorem columnStack_gram {r : j → ℕ} (W : ∀ i, Matrix n (Fin (r i)) ℂ) :
    columnStack W * (columnStack W)ᴴ = ∑ i, W i * (W i)ᴴ := by
  ext u v
  simp only [columnStack, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Fintype.sum_sigma]

omit [DecidableEq n] in
theorem exists_column_stack [Nonempty n] (q : j → Mat) (hq : ∀ i, IsProj (q i))
    (hTrace : (∑ i, normalizedTrace (q i)) ≤ 3) :
    ∃ r : j → ℕ, ∃ W : ∀ i, Matrix n (Fin (r i)) ℂ,
      (∀ i, (W i)ᴴ * W i = 1 ∧ W i * (W i)ᴴ = q i) ∧
      Fintype.card (Σ i, Fin (r i)) ≤ 3 * Fintype.card n ∧
      columnStack W * (columnStack W)ᴴ = ∑ i, q i := by
  have h (i : j) : ∃ r : ℕ, (q i).trace.re = r := (hq i).trace_re_nat
  choose r hr using h
  have hW (i : j) : ∃ W : Matrix n (Fin (r i)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = q i := by
    obtain ⟨W, h₁, h₂⟩ := (hq i).exists_isometry (Fin (r i)) (by rw [Fintype.card_fin, hr])
    refine ⟨W, h₁, IsProj.eq_of_le_of_trace (hq i) (isProj_of_isometry h₁) ?_ ?_⟩
    · rw [← Matrix.mul_assoc, h₂]
    · rw [trace_mul_conjTranspose_self h₁, Fintype.card_fin]
      exact Complex.ext (by simp [hr]) (by simp [psd_trace_im (hq i).posSemidef])
  choose W hW using hW
  refine ⟨r, W, hW, ?_, ?_⟩
  · have hd : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    unfold normalizedTrace at hTrace
    simp only [hr, ← Finset.sum_div] at hTrace
    have hR := (div_le_iff₀ hd).mp hTrace
    have hNat : (∑ i, r i) ≤ 3 * Fintype.card n := by exact_mod_cast hR
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hNat
  · rw [columnStack_gram]
    exact Finset.sum_congr rfl fun i _ => (hW i).2

end Papers.LowTotalDegree.BCSHalting.ALTStackedFamily
