module

public import Papers.LowTotalDegree.ProjectionPCPFieldRecovery
import Mathlib.Tactic

/-! Condition on clause jobs, preserving the exact uniform clause
and noisy-curve law. The final alternating point comparison uses the
outer decoder's same two projective measurements and mixed state. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPOuterClauseChain

open Finset Cslib.Quantum Matrix StrategyMatrix EndToEnd
open BCSHalting RecoveryDistance LocalVerifierSampler
open ProjectionPCPCurves ProjectionPCPFieldCurves ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPOuterPointChain ProjectionPCPFieldRecovery
open scoped BigOperators ComplexOrder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)
local notation "Outer" => (Fin m → F)
local notation "Score" => Fin ℓ → Outer → F → ℝ

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def clauseAverage (f : Score) : ℝ :=
  𝔼 i : Fin ℓ, 𝔼 w : Outer, 𝔼 t ∈ outside C.outerNodes, f i w t

theorem clauseAverage_mono {f g : Score} (h : ∀ i w t, f i w t ≤ g i w t) :
    clauseAverage C f ≤ clauseAverage C g := by
  unfold clauseAverage
  simp only [Finset.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun w _ => ?_
  exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => h i w t) (by positivity)

omit [Field F] in
theorem clauseAverage_add (f g : Score) :
    clauseAverage C (fun i w t => f i w t + g i w t) = clauseAverage C f + clauseAverage C g := by
  unfold clauseAverage
  simp only [Finset.expect_add_distrib]

omit [Field F] in
theorem clauseAverage_scale (k : ℝ) (f : Score) :
    clauseAverage C (fun i w t => k * f i w t) = k * clauseAverage C f := by
  unfold clauseAverage
  simp only [← Finset.mul_expect]

theorem clauseAverage_point (hℓ : 0 < ℓ) (hq : 3 < Fintype.card F) (f : Outer → ℝ) :
    clauseAverage C (fun i w t => f (outerPoint C (.inr (i, w)) t)) = 𝔼 x : Outer, f x := by
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  unfold clauseAverage
  have h (i : Fin ℓ) :
      (𝔼 w : Outer, 𝔼 t ∈ outside C.outerNodes, f (outerPoint C (.inr (i, w)) t)) =
        𝔼 x : Outer, f x := by
    rw [Finset.expect_comm]
    exact outer_clause_uniform C hq i f
  simp_rw [h, Fintype.expect_const]

def crossAt (P : Job F m ℓ → POVM (Pt → F) ι) (j : Job F m ℓ) (t : F) : ℝ :=
  MixedBlock.prob S.state (P j) (outerBob S (outerPoint C j t))
    (fun g y => g (moment s t) ≠ y)

theorem clause_cross_le (P : Job F m ℓ → POVM (Pt → F) ι) :
    clauseAverage C (fun i w t => crossAt C S P (.inr (i, w)) t) ≤
      2 * outerPointError C S P := by
  unfold outerPointError curveAverage jobAverage
  simp only [Fintype.expect_const]
  let L := 𝔼 l : Line F m, 𝔼 t : F, crossAt C S P (.inl l) t
  let R := clauseAverage C (fun i w t => crossAt C S P (.inr (i, w)) t)
  change R ≤ 2 * ((L + R) / 2)
  have hL : 0 ≤ L := expect_nonneg fun _ _ => expect_nonneg fun _ _ => prob_nonneg S.positive _ _ _
  linarith only [hL]

variable (P : Job F m ℓ → POVM ((Fin s → F) → F) ι)
variable (A : POVM ((Fin m → F) → F) ι) (B : POVM ((Fin m → F) → F) κ)

def wholeOuterCompare (i : Fin ℓ) (w : Outer) (t : F) : ℝ :=
  MixedBlock.prob S.state (P (.inr (i, w))) B
    (fun g f => g (moment s t) ≠ f (outerPoint C (.inr (i, w)) t))

theorem clause_outer_chain (i : Fin ℓ) (w : Outer) (t : F) :
    wholeOuterCompare C S P B i w t ≤
      3 * (crossAt C S P (.inr (i, w)) t +
        MixedBlock.prob S.state A (outerBob S (outerPoint C (.inr (i, w)) t))
          (fun f y => f (outerPoint C (.inr (i, w)) t) ≠ y) +
        MixedBlock.prob S.state A B (fun a b => a ≠ b)) := by
  let j : Job F m ℓ := .inr (i, w)
  let x := outerPoint C j t
  have h := chain3 S.positive (mapOutcome (fun g => g (moment s t)) (P j))
    (mapOutcome (fun a => a x) A) (mapOutcome id (outerBob S x)) (mapOutcome (fun b => b x) B)
  simp only [prob_map S.positive, id_eq] at h
  have hLast := prob_mono S.positive A B (bad := fun a b => a x ≠ b x)
    (worse := fun a b => a ≠ b) (fun _ _ hn he => hn (congrFun he x))
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLast) (by norm_num))

theorem clause_outer_point_budget (hℓ : 0 < ℓ) (hq : 3 < Fintype.card F)
    (read : F → Bool) (signs : Fin ℓ → Fin 3 → Bool)
    (hCross : outerPointError C S P ≤ 126 * sharpBlockConstant 100 * fieldLoss C S read signs)
    (hPoint : (∑ x : Outer,
      MixedBlock.prob S.state A (outerBob S x) (fun f y => f x ≠ y) / Fintype.card Outer) ≤
        sharpBlockConstant 100 * (252 * sharpBlockConstant 100 * fieldLoss C S read signs))
    (hPair : MixedBlock.prob S.state A B (fun a b => a ≠ b) ≤
      sharpBlockConstant 100 * (252 * sharpBlockConstant 100 * fieldLoss C S read signs)) :
    clauseAverage C (wholeOuterCompare C S P B) ≤
      2268 * sharpBlockConstant 100 ^ 2 * fieldLoss C S read signs := by
  have h := clauseAverage_mono C (clause_outer_chain C S P A B)
  rw [clauseAverage_scale, clauseAverage_add, clauseAverage_add] at h
  let f (x : Outer) := MixedBlock.prob S.state A (outerBob S x) (fun g y => g x ≠ y)
  have hMarg : clauseAverage C (fun i w t => f (outerPoint C (.inr (i, w)) t)) = 𝔼 x : Outer, f x :=
    clauseAverage_point C hℓ hq f
  change _ ≤ 3 * ((clauseAverage C (fun i w t => crossAt C S P (.inr (i, w)) t) +
    clauseAverage C (fun i w t => f (outerPoint C (.inr (i, w)) t))) +
    clauseAverage C (fun _ _ _ => MixedBlock.prob S.state A B (fun a b => a ≠ b))) at h
  rw [hMarg] at h
  have hq0 : (outside C.outerNodes).Nonempty :=
    card_pos.mp (by rw [card_outside _ C.outerInjective]; omega)
  let _ : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have hConst : clauseAverage C (fun _ _ _ => MixedBlock.prob S.state A B (fun a b => a ≠ b)) =
      MixedBlock.prob S.state A B (fun a b => a ≠ b) := by
    unfold clauseAverage
    simp only [Finset.expect_const hq0, Fintype.expect_const]
  rw [hConst, Fintype.expect_eq_sum_div_card, sum_div] at h
  have hCross2 : clauseAverage C (fun i w t => crossAt C S P (.inr (i, w)) t) ≤
      252 * sharpBlockConstant 100 * fieldLoss C S read signs :=
    (clause_cross_le C S P).trans (by
      have h2 := mul_le_mul_of_nonneg_left hCross (show (0 : ℝ) ≤ 2 by norm_num)
      linarith only [h2])
  have hK : 1 ≤ sharpBlockConstant 100 := by norm_num [sharpBlockConstant]
  obtain ⟨h₁, h₂, h₃⟩ := loss_nonneg C S read signs
  have hSum := losses_sum C S read signs
  have hE : 0 ≤ fieldLoss C S read signs := by linarith only [h₁, h₂, h₃, hSum]
  have hUp := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg (zero_le_one.trans hK) hE)
  dsimp only [f] at h
  nlinarith only [h, hCross2, hPoint, hPair, hUp]

end Papers.LowTotalDegree.ProjectionPCPOuterClauseChain
