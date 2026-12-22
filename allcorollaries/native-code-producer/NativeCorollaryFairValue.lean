import NativeFinalLegalValue
import Mathlib.Tactic

set_option autoImplicit false
namespace HaltingLCS.NativeCorollaryFairValue

open Papers.LowTotalDegree.BCSHalting QuantumParallelRepetition
open scoped BigOperators
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Reuse physical state and measurements under a change of question law. -/
def changeGame {G H : Game X Y A B} (S : Strategy G) : Strategy H :=
  ⟨S.Alice,S.Bob,S.state,S.aliceMeasurement,S.bobMeasurement⟩

noncomputable def rejection {G : Game X Y A B} (S : Strategy G) (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, if G.predicate x y a b = true then 0 else S.outcomeProbability x y a b

theorem rejection_nonneg {G : Game X Y A B} (S : Strategy G) (x : X) (y : Y) :
    0 ≤ rejection S x y := by
  unfold rejection
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split
    · exact le_rfl
    · exact S.outcomeProbability_nonneg x y a b

theorem loss_eq {G : Game X Y A B} (S : Strategy G) :
    (∑ x, ∑ y, G.questionWeight x y * rejection S x y) = 1 - S.winProbability := by
  have h (x : X) (y : Y) :
      rejection S x y +
        (∑ a, ∑ b, if G.predicate x y a b = true then S.outcomeProbability x y a b else 0)
      = 1 := by
    unfold rejection
    simp only [← Finset.sum_add_distrib]
    convert S.outcomeProbability_normalized x y using 3
    split <;> simp_all
  unfold Strategy.winProbability
  rw [← G.weight_normalized, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have hm := congrArg (fun z => G.questionWeight x y * z) (h x y)
  simp only [mul_add, mul_one] at hm
  linarith only [hm]

theorem fair_value_le {G H : Game X Y A B} (hp : H.predicate = G.predicate)
    (hw : ∀ x y, G.questionWeight x y / 2 ≤ H.questionWeight x y)
    {gap : ℝ} (hg : entangledValue G ≤ 1-gap) (hBound : 0 ≤ 1-gap/2) :
    entangledValue H ≤ 1-gap/2 := by
  unfold entangledValue
  by_cases h : (Set.range (Strategy.winProbability (G := H))).Nonempty
  · apply csSup_le h
    rintro _ ⟨S,rfl⟩
    let T : Strategy G := changeGame S
    have he (x : X) (y : Y) : rejection T x y = rejection S x y := by
      unfold rejection
      rw [hp]
      rfl
    have hLoss := calc
      (∑ x, ∑ y, G.questionWeight x y * rejection T x y) / 2
          = ∑ x, ∑ y, (G.questionWeight x y / 2) * rejection T x y := by
              simp only [Finset.sum_div]; congr with x; congr with y; ring
      _ ≤ ∑ x, ∑ y, H.questionWeight x y * rejection S x y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [he]
        exact mul_le_mul_of_nonneg_right (hw x y) (rejection_nonneg S x y)
    rw [loss_eq T,loss_eq S] at hLoss
    have ht := (le_csSup (winProbabilities_bddAbove G) ⟨T,rfl⟩).trans hg
    linarith only [hLoss,ht]
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]
    exact hBound

theorem fair_perfect {G H : Game X Y A B} (hp : H.predicate = G.predicate)
    (hw : ∀ x y, 0 < H.questionWeight x y → 0 < G.questionWeight x y)
    (S : Strategy G) (hS : S.winProbability = 1) :
    ∃ T : Strategy H, T.winProbability = 1 := by
  let T : Strategy H := changeGame S
  have he (x : X) (y : Y) : rejection T x y = rejection S x y := by
    unfold rejection
    rw [hp]
    rfl
  have hzero : (∑ x, ∑ y, G.questionWeight x y * rejection S x y) = 0 := by
    rw [loss_eq, hS, sub_self]
  have hn (x : X) (y : Y) : 0 ≤ G.questionWeight x y * rejection S x y :=
    mul_nonneg (G.weight_nonneg x y) (rejection_nonneg S x y)
  have hG (x : X) (y : Y) : G.questionWeight x y * rejection S x y = 0 := by
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j)).1 hzero x (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn x j)).1 hx y (Finset.mem_univ _)
  have hH (x : X) (y : Y) : H.questionWeight x y * rejection T x y = 0 := by
    by_cases hh : 0 < H.questionWeight x y
    · rw [he, (mul_eq_zero.mp (hG x y)).resolve_left (ne_of_gt (hw x y hh)), mul_zero]
    · rw [le_antisymm (le_of_not_gt hh) (H.weight_nonneg x y),zero_mul]
  have hT := loss_eq T
  simp only [hH, Finset.sum_const_zero] at hT
  exact ⟨T,by linarith only [hT]⟩

end HaltingLCS.NativeCorollaryFairValue

#print axioms HaltingLCS.NativeCorollaryFairValue.fair_value_le

#print axioms HaltingLCS.NativeCorollaryFairValue.fair_perfect
