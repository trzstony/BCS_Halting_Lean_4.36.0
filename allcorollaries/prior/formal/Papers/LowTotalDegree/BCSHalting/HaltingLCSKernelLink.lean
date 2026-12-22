module

public import Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
import Mathlib.Tactic

/-! Exact weighted correction inequality for the repeated-input curve
branch, in the original input law. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection

open Finset Polynomial CVY CVY.Weighted
open scoped BigOperators

variable {F B I : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype B] [Nonempty B] [Fintype I] [DecidableEq I] {n p d : ℕ}

theorem weighted_link_cost (nodes : Fin p → F) (hn : Function.Injective nodes)
    (hroom : p < Fintype.card F) (hd : 2 * (d * p) ≤ Fintype.card F - p)
    (points : Fin n → Fin p → Point I F) (i : Fin p)
    (x : Fin n → Bool) (μ : PMF (Fin n)) (lambda : F → Bool)
    (enc : F → B → Bool)
    (he : ∀ a b, a ≠ b → 2 * hammingDist (enc a) (enc b) = Fintype.card B)
    (P : MvPolynomial I F) (hp : P.totalDegree ≤ d)
    (raw : Point I F → B → Bool)
    (candidate : Fin n → Point I F → F[X])
    (hq : ∀ a w, (candidate a w).natDegree ≤ d * p) :
    (bitRealExpect μ (fun a =>
      if x a ≠ lambda (MvPolynomial.eval (points a i) P) then (1 / 8 : ℝ) else 0)) ≤
      (bitRealExpect μ (fun a => 𝔼 w : Point I F,
        relDist (readLink nodes (points a) w raw (x a))
          (proofLink nodes enc lambda (nodes i) (candidate a w)))) +
      (𝔼 z : Point I F, relDist (raw z) (enc (MvPolynomial.eval z P))) / 2 := by
  let target (z : Point I F) := enc (MvPolynomial.eval z P)
  let loss (a : Fin n) (w : Point I F) :=
    relDist (readLink nodes (points a) w raw (x a))
      (proofLink nodes enc lambda (nodes i) (candidate a w))
  let shift (a : Fin n) (w : Point I F) :=
    relDist (readLink nodes (points a) w raw (x a)) (readLink nodes (points a) w target (x a))
  have tri (a : Fin n) (w : Point I F) :
      (if x a ≠ lambda (MvPolynomial.eval (points a i) P) then (1 / 8 : ℝ) else 0) ≤
        loss a w + shift a w := by
    by_cases h : x a = lambda (MvPolynomial.eval (points a i) P)
    · simp only [h, ne_eq, not_true_eq_false, ite_false]
      unfold loss shift relDist
      positivity
    · rw [ite_eq_left h, add_comm]
      refine (bad_link_cost nodes hn hroom (points a) w enc he hd P hp (candidate a w)
        (hq a w) lambda i (x a) h).trans ?_
      have ht := relDist_triangle (readLink nodes (points a) w target (x a))
        (readLink nodes (points a) w raw (x a))
        (proofLink nodes enc lambda (nodes i) (candidate a w))
      simpa only [shift, loss, relDist, hammingDist_comm (readLink nodes (points a) w target (x a))
        (readLink nodes (points a) w raw (x a))] using ht
  have hs (a : Fin n) (w : Point I F) : shift a w =
      relDist (read nodes (points a) w raw) (read nodes (points a) w target) / 2 := by
    dsimp only [shift]
    rw [readLink, readLink, relDist_sum_halves]
    simp [relDist]
  calc
    _ ≤ bitRealExpect μ (fun a => 𝔼 w : Point I F, (loss a w + shift a w)) := by
      apply realExpect_mono
      intro a
      have huz := expect_le_expect (s := (univ : Finset (Point I F))) (fun w _ => tri a w)
      simpa only [expect_const univ_nonempty] using huz
    _ = _ := by
      simp only [expect_add_distrib, realExpect_add, hs, div_eq_mul_inv, ← expect_mul,
        curve_replace_cost nodes hn hroom, realExpect_const, loss, target]

end Papers.LowTotalDegree.BCSHalting.HaltingLCSKernelCurveCorrection
