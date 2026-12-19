module

public import Papers.LowTotalDegree.ProjectionPCPShortRepairChain
public import Papers.LowTotalDegree.ProjectionPCPErrorBudget
import Mathlib.Tactic

/-! The arbitrary-coordinate bound integrates the two translated uniform
repair slots, keeping the original occurrence distribution unrestricted. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPShortRepairAverage

open Matrix Finset Cslib.Quantum
open BCSHalting.RecoveryTripleDesign BCSHalting.RecoveryPuncturedDesign BCSHalting.RecoveryDistance
open ProjectionPCPShortTables ProjectionPCPShortOccurrence ProjectionPCPShortRepairChain
open scoped BigOperators ComplexOrder

section Mean

variable {Ω : Type} [Fintype Ω]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

end Mean

variable {J ι κ : Type} [Fintype J] [DecidableEq J]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


set_option autoImplicit false

variable (ρ : Matrix (ι × κ) (ι × κ) ℂ)
    (r : Point J Bit) (T : Partner r → POVM (Fin 4) ι)
    (B : Point J Bit → POVM Bit κ)
    (P : POVM (Point J Bit → Bit) ι) (Q : POVM (Point J Bit → Bit) κ)

def meanRaw (k : Fin 3) : ℝ := 𝔼 t : Partner r, raw ρ (T t) B (chosenPair r t) k

def meanMixed (k : Fin 3) : ℝ := 𝔼 t : Partner r, mixed ρ (T t) Q (chosenPair r t) k

def meanPoint : ℝ := 𝔼 x : (Point J Bit), decoded ρ P B x

def totalRaw : ℝ := meanRaw ρ r T B 0 + meanRaw ρ r T B 1 + meanRaw ρ r T B 2

theorem meanRaw_nonneg (hρ : ρ.PosSemidef) (k : Fin 3) : 0 ≤ meanRaw ρ r T B k := by
  have h := mean_mono (f := fun _ : Partner r => 0)
    (g := fun t : Partner r => raw ρ (T t) B (chosenPair r t) k)
    (fun t => prob_nonneg hρ (T t) (B (entry (chosenPair r t) k)) _)
  simpa [meanRaw, raw, Fintype.expect_eq_sum_div_card] using h

theorem partner_nonempty (hcard : 2 ≤ Fintype.card (Point J Bit)) : Nonempty (Partner r) := by
  have hCard : 0 < ((univ : Finset (Point J Bit)).erase r).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨t, ht⟩ := card_pos.mp hCard
  exact ⟨⟨t, (mem_erase.mp ht).1⟩⟩

theorem mean_forward (hρ : ρ.PosSemidef) (hcard : 2 ≤ Fintype.card (Point J Bit)) (k : Fin 3) :
    meanMixed ρ r T Q k ≤ 3 * (meanRaw ρ r T B k +
      (𝔼 t : Partner r, decoded ρ P B (entry (chosenPair r t) k)) + pair ρ P Q) := by
  let _ : Nonempty (Partner r) := partner_nonempty r hcard
  have h := mean_mono (fun t : Partner r => forward_chain ρ hρ (T t) B P Q (chosenPair r t) k)
  rw [← mul_expect, expect_add_distrib, expect_add_distrib, Fintype.expect_const] at h
  exact h

theorem mean_backward (hρ : ρ.PosSemidef) (hcard : 2 ≤ Fintype.card (Point J Bit)) :
    decoded ρ P B r ≤ 3 * (pair ρ P Q + meanMixed ρ r T Q 0 + meanRaw ρ r T B 0) := by
  let _ : Nonempty (Partner r) := partner_nonempty r hcard
  have h := mean_mono (fun t : Partner r => back_chain ρ hρ (T t) B P Q (chosenPair r t) 0)
  change (𝔼 _t : Partner r, decoded ρ P B r) ≤ _ at h
  rw [Fintype.expect_const, ← mul_expect, expect_add_distrib, expect_add_distrib,
    Fintype.expect_const] at h
  exact h

theorem mean_target (hρ : ρ.PosSemidef)
    (hQ : ∀ (p : OrderedPair J Bit) w, Q.effect w ≠ 0 → even (block p.val.1 p.val.2) w) :
    meanMixed ρ r T Q 0 ≤ meanMixed ρ r T Q 1 + meanMixed ρ r T Q 2 := by
  have h := mean_mono (fun t : Partner r =>
    supported_target ρ hρ (T t) Q (chosenPair r t) (hQ (chosenPair r t)))
  rwa [expect_add_distrib] at h

theorem occurrence_estimate (hρ : ρ.PosSemidef) (hcard : 2 ≤ Fintype.card (Point J Bit))
    (hQ : ∀ (p : OrderedPair J Bit) w, Q.effect w ≠ 0 → even (block p.val.1 p.val.2) w) :
    decoded ρ P B r ≤ 3 * (pair ρ P Q +
      3 * (totalRaw ρ r T B + 4 * meanPoint ρ B P + 2 * pair ρ P Q) + totalRaw ρ r T B) := by
  have hBack := mean_backward ρ r T B P Q hρ hcard
  have hTar := mean_target ρ r T Q hρ hQ
  have hOne := mean_forward ρ r T B P Q hρ hcard 1
  have hTwo := mean_forward ρ r T B P Q hρ hcard 2
  change meanMixed ρ r T Q 1 ≤
    3 * (meanRaw ρ r T B 1 + (𝔼 t : Partner r, decoded ρ P B t.val) + pair ρ P Q) at hOne
  change meanMixed ρ r T Q 2 ≤
    3 * (meanRaw ρ r T B 2 + (𝔼 t : Partner r, decoded ρ P B (shift r t).val) + pair ρ P Q) at hTwo
  have hf (x : (Point J Bit)) : 0 ≤ decoded ρ P B x := prob_nonneg hρ P (B x) _
  have hShift := shifted_partner_average_le r hcard (decoded ρ P B) hf
  have hPart := partner_average_le r hcard (decoded ρ P B) hf
  have h0 := meanRaw_nonneg ρ r T B hρ 0
  have h1 := meanRaw_nonneg ρ r T B hρ 1
  have h2 := meanRaw_nonneg ρ r T B hρ 2
  unfold meanPoint totalRaw
  linarith only [hBack, hTar, hOne, hTwo, hShift, hPart, h0, h1, h2]

end Papers.LowTotalDegree.ProjectionPCPShortRepairAverage
