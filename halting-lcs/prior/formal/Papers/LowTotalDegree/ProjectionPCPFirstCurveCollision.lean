module

public import Papers.LowTotalDegree.ProjectionPCPFirstCurveChain
public import Papers.LowTotalDegree.ProjectionPCPCollisionTransfer
import Mathlib.Tactic

/-! For the actual inner curve, equality as polynomials is detected
by the uniform test outside its forced nodes. This transfers the
parameter-averaged point event to the whole-polynomial event without
letting the measurements depend on the tested parameter. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFirstCurveCollision

open Matrix Cslib.Quantum Polynomial EndToEnd Finset
open BCSHalting RecoveryDistance
open ProjectionPCPCurves ProjectionPCPCurveRestriction ProjectionPCPCollisionTransfer
open ProjectionPCPFieldSampler ProjectionPCPFieldChecks
open ProjectionPCPFirstLineDecode ProjectionPCPFirstCurveChain
open scoped BigOperators ComplexOrder Kronecker

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m ℓ q s : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Pt" => (Fin s → F)

theorem code_rep {g : Pt → F} (h : g ∈ code F s s) :
    ∃ U : MvPolynomial (Fin s) F, U.totalDegree ≤ s ∧
      ∀ x, g x = MvPolynomial.eval x U := by
  simpa only [EndToEnd.code, mem_filter, mem_univ, true_and] using h

def selectedPolynomial (g : Pt → F) : MvPolynomial (Fin s) F :=
  if h : g ∈ code F s s then Classical.choose (code_rep h) else 0

theorem selected_degree (g : Pt → F) : (selectedPolynomial g).totalDegree ≤ s := by
  unfold selectedPolynomial
  split_ifs with h
  · exact (Classical.choose_spec (code_rep h)).1
  · simp

theorem eval_selected {g : Pt → F} (h : g ∈ code F s s) (z : Pt) :
    MvPolynomial.eval z (selectedPolynomial g) = g z := by
  rw [selectedPolynomial, dite_eq_left h]
  exact ((Classical.choose_spec (code_rep h)).2 z).symm

variable (C : Config F m ℓ q) (S : Strategy F m ℓ s ι κ)

def restricted (j : Job F m ℓ) (t : F) (w : Pt) (g : Pt → F) : F[X] :=
  restrict (innerCurve C j t w) (selectedPolynomial g)

theorem restricted_degree (j : Job F m ℓ) (t : F) (w : Pt) (g : Pt → F) :
    (restricted C j t w g).natDegree ≤ 4 * s := by
  have h : innerCount j ≤ 4 := by cases j <;> simp [innerCount]
  have hd := natDegree_curve_restrict_le _ (innerParameters_injective C j)
    (innerTargets C j t) w (selectedPolynomial g) (selected_degree g)
  refine hd.trans ?_
  rw [Nat.mul_comm 4 s]
  exact Nat.mul_le_mul_left s h

theorem eval_restricted {g : Pt → F} (h : g ∈ code F s s) (j : Job F m ℓ) (t : F) (w : Pt) (u : F) :
    (restricted C j t w g).eval u = g (innerPoint C j t w u) := by
  unfold restricted innerCurve
  rw [eval_curve_restrict]
  exact eval_selected h _

/-- No assumption about Alice's answers beyond the actual finite
alphabet is needed: all such polynomials have degree at most 4s. -/
theorem inner_curve_collision
    (Q : Job F m ℓ → POVM (Pt → F) κ) (hQ : ∀ j g, g ∉ code F s s → (Q j).effect g = 0)
    (hRoom : 8 * s + 4 ≤ Fintype.card F) (hs : 0 < s)
    (j : Job F m ℓ) (t : F) (w : Pt) :
    MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
      (fun a g => decodeAnswer a ≠ restricted C j t w g) ≤
        2 * (𝔼 u ∈ innerAllowed C j, MixedBlock.prob S.state (curveAlice C S j t w) (Q j)
          (fun a g => (decodeAnswer a).eval u ≠ g (innerPoint C j t w u))) := by
  classical
  let A := curveAlice C S j t w
  let U := innerAllowed C j
  let R := restricted C j t w
  let weight (a : Answer F s) (g : Pt → F) :=
    ((A.effect a ⊗ₖ (Q j).effect g) * S.state).trace.re
  have hu : 2 * (4 * s) ≤ U.card := by
    have hCount : innerCount j ≤ 4 := by cases j <;> simp [innerCount]
    change _ ≤ (outside (innerParameters C j)).card
    rw [card_outside _ (innerParameters_injective C j)]
    omega
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hColl := transfer_eval_mismatches U hne decodeAnswer R (4 * s)
    natDegree_decodeAnswer (restricted_degree C j t w) hu weight
    (pair_mass_nonneg S.positive A (Q j))
  have hEq : MixedBlock.prob S.state A (Q j) (fun a g => decodeAnswer a ≠ R g) =
      ∑ a, ∑ g, if decodeAnswer a ≠ R g then weight a g else 0 := by
    unfold MixedBlock.prob
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
    by_cases h : decodeAnswer a ≠ R g <;> simp [h, weight]
  change MixedBlock.prob S.state A (Q j) (fun a g => decodeAnswer a ≠ R g) ≤ _
  rw [hEq]
  apply hColl.trans
  refine le_of_eq (congrArg (fun x : ℝ => 2 * x) ?_)
  simp only [evalMismatch, Finset.mul_expect]
  simp_rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro u _
  unfold MixedBlock.prob
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g ∈ code F s s
  · rw [show (R g).eval u = g (innerPoint C j t w u) from eval_restricted C hg j t w u]
    split_ifs <;> simp [weight, A]
  · simp [weight, A, hQ j g hg, mul_ite]

end Papers.LowTotalDegree.ProjectionPCPFirstCurveCollision
