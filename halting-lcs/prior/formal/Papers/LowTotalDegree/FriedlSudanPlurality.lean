module

public import Papers.LowTotalDegree.BlockAssembly
import Mathlib.Tactic

/-! Least-error lines, pointwise minimum and the factor-two movement bound. -/

@[expose] public section

namespace Papers.LowTotalDegree.FriedlSudanProof

open Finset EndToEnd FilterIteration TracialSignDecoding

variable {X S : Type} [Fintype X] [DecidableEq X] [Finite S] [DecidableEq S]

/-- Symbol error charged at one coordinate of the table. -/
noncomputable def coordinateLoss (μ : Finset X → ℝ)
    (g : Finset X → X → S) (x : X) (a : S) : ℝ :=
  ∑ b, queryWeight μ (b, x) * mismatch (g b x) a

omit [Finite S] in
/-- The actual mean error of the suggested word is the sum of the coordinate losses. -/
theorem loss_eq_coordinate (μ : Finset X → ℝ) (g : Finset X → X → S) (f : X → S) :
    loss μ g f = ∑ x, coordinateLoss μ g x (f x) := by
  classical
  unfold loss coordinateLoss
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have h (x : X) : queryWeight μ (b, x) * mismatch (g b x) (f x) =
      if x ∈ b.filter (fun y => g b y ≠ f y) then μ b / (b.card : ℝ) else 0 := by
    simp only [queryWeight, mismatch, mem_filter]
    by_cases hx : x ∈ b <;> by_cases he : g b x = f x <;> simp [hx, he, div_eq_mul_inv]
  simp only [h, ← sum_filter, sum_const, nsmul_eq_mul]
  have hh : univ.filter (fun x => x ∈ b.filter (fun y => g b y ≠ f y)) =
      b.filter (fun y => g b y ≠ f y) := by ext x; simp
  rw [hh]
  ring

/-- A pointwise optimum against the block-answer table exists over the finite alphabet. -/
theorem exists_plurality [Nonempty S] (μ : Finset X → ℝ) (g : Finset X → X → S) :
    ∃ c : X → S, ∀ x a, coordinateLoss μ g x (c x) ≤ coordinateLoss μ g x a := by
  classical
  let _ := Fintype.ofFinite S
  have h (x : X) : ∃ y, ∀ a, coordinateLoss μ g x y ≤ coordinateLoss μ g x a := by
    obtain ⟨y, _, hy⟩ := exists_min_image univ (coordinateLoss μ g x) univ_nonempty
    exact ⟨y, fun a => hy a (mem_univ a)⟩
  choose c hc using h
  exact ⟨c, hc⟩

omit [Finite S] in
/-- The finite-word distance moved by plurality correction is at most twice the original
loss. This holds for any pair law and any original proposed block-answer table. -/
theorem plurality_moves_le {μ : Finset X → ℝ} (hμ : IsPairLaw μ)
    (g : Finset X → X → S) (f c : X → S)
    (hc : ∀ x a, coordinateLoss μ g x (c x) ≤ coordinateLoss μ g x a) :
    wordDist univ f c ≤ 2 * loss μ g f := by
  rw [loss_eq_coordinate]
  unfold wordDist
  rw [card_univ, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← hμ.marginal_eq x, Finset.sum_mul]
  calc
    _ ≤ ∑ b, queryWeight μ (b, x) *
        (mismatch (g b x) (f x) + mismatch (g b x) (c x)) := by
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (query_nonneg hμ (b, x))
      rw [mismatch_symm (g b x) (f x)]
      exact mismatch_triangle _ _ _
    _ = coordinateLoss μ g x (f x) + coordinateLoss μ g x (c x) := by
      simp only [coordinateLoss, mul_add, sum_add_distrib]
    _ ≤ _ := by linarith [hc x (f x)]

end Papers.LowTotalDegree.FriedlSudanProof
