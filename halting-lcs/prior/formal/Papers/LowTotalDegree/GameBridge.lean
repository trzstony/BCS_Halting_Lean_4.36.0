module

public import Papers.LowTotalDegree.EndToEnd
import Mathlib.Tactic

/-! The cslib strategy loss is the average of the symbol-disagreement experiments in the source. -/

@[expose] public section

namespace Papers.LowTotalDegree.EndToEnd

open Finset Cslib.PCP

variable {X Sig : Type} [Fintype X] [DecidableEq X] [Fintype Sig]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The game loss is the literal block/point-weighted probability of symbol disagreement. -/
theorem block_loss_eq {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    {G : TwoProverGame (Finset X) X (X → Sig) Sig} (hG : IsBlockGame μ G)
    (St : QuantumStrategy (Finset X) X (X → Sig) Sig ι κ) :
    1 - G.quantumWinProb St =
      ∑ S, ∑ x, (μ S * (if x ∈ S then (1 : ℝ) else 0) / S.card) *
        pr St.state (St.alice S) (St.bob x) (fun g a => g x ≠ a) := by
  classical
  let w (S : Finset X) (x : X) : ℝ := μ S * (if x ∈ S then 1 else 0) / S.card
  have hw : ∑ S, ∑ x, w S x = 1 := by
    rw [Finset.sum_comm]
    have hmarg (x : X) : ∑ S, w S x = 1 / Fintype.card X := by
      simpa only [w, mul_div_assoc] using hμ.marginal_eq x
    have hX : (Fintype.card X : ℝ) ≠ 0 := by
      have := hμ.two_le_card
      exact_mod_cast (show Fintype.card X ≠ 0 by omega)
    simp [hmarg, hX]
  have hsplit (S : Finset X) (x : X) :
      (∑ g, ∑ a, if G.accepts S x g a then St.prob S x g a else 0) +
          pr St.state (St.alice S) (St.bob x) (fun g a => g x ≠ a) = 1 := by
    unfold pr QuantumStrategy.prob
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hG.accepts]
    rw [← St.sum_prob S x]
    refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
    by_cases h : g x = a <;> simp [h, QuantumStrategy.prob]
  rw [G.quantumWinProb_eq_sum]
  simp_rw [hG.questions]
  change 1 - (∑ S, ∑ x, w S x *
    (∑ g, ∑ a, if G.accepts S x g a then St.prob S x g a else 0)) =
      ∑ S, ∑ x, w S x * pr St.state (St.alice S) (St.bob x) (fun g a => g x ≠ a)
  rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine hw.symm.trans (sum_congr rfl fun S _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add, add_comm, hsplit, mul_one]

end Papers.LowTotalDegree.EndToEnd
