module

public import Papers.LowTotalDegree.GridCMSInterpolation
public import Papers.LowTotalDegree.GridCMSCount
import Mathlib.Tactic

/-! Error of the interpolated global word and exact mean over actual
hyperplanes. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F K : Type} [DecidableEq D] [Fintype D] [Nonempty D] [Fintype F] [Nonempty F] [Field K]

/-- Choosing a random coordinate hyperplane and a uniform point on it
has the uniform original point as its marginal. -/
theorem plane_mean_eq (u : (D → F) → ℝ) :
    (𝔼 h : GridPlane D F, 𝔼 x, u (planeProject h x)) = 𝔼 x, u x := by
  rw [Fintype.expect_prod_type]
  have h (i : D) : (𝔼 a : F, 𝔼 x, u (update x i a)) = 𝔼 x, u x := by
    rw [expect_comm]
    exact Fintype.expect_expect_update u i
  simp only [planeProject, h, Fintype.expect_const]

set_option maxHeartbeats 400000 in
-- Convert the complement of the heavy cover into the exact density threshold.
open scoped Classical in
omit [Nonempty F] in
theorem cms_light_planes_interpolate (C : Submodule K (F → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    (g : GridPlane D F → (D → F) → K) (hg : planeLegal (↑C : Set (F → K)) g)
    {d : ℕ} (hd : d ≤ Fintype.card F)
    (hCcard : ∀ f k : C, f ≠ k →
      (univ.filter (fun a => f.val a = k.val a)).card + d ≤ Fintype.card F)
    (hgraph : ∀ h k, planeConflict g h k →
      (Fintype.card D - 2) * d ≤ planeDegree g h + planeDegree g k)
    (hsize : (planeHeavy g d).card < (Fintype.card D - 1) * d) :
    ∃ v : (D → F) → K, (∀ i x, (fun a => v (update x i a)) ∈ C) ∧
      ∀ h ∈ planeLight g d, ∀ x, x h.1 = h.2 → v x = g h x := by
  let I := planeLight g d
  have hcard := planeLight_card_add_heavy g d
  have hthreshold : (Fintype.card D - 1) * (Fintype.card F - d) + Fintype.card F < I.card := by
    have hm₁ : 1 ≤ Fintype.card D := by exact Fintype.card_pos
    have hsum : (Fintype.card D - 1) * (Fintype.card F - d) + Fintype.card F +
        (Fintype.card D - 1) * d = Fintype.card D * Fintype.card F := by
      calc
        _ = (Fintype.card D - 1) * (Fintype.card F - d + d) + Fintype.card F := by ring
        _ = _ := by
          rw [Nat.sub_add_cancel hd, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm₁]
    change I.card + (planeHeavy g d).card = _ at hcard
    omega
  obtain ⟨p,q,hpq,hp,hq⟩ := planeFiber_two_large I hthreshold
  have hn (i : D) (hi : Fintype.card F - d < (planeFiber I i).card) :
      (planeFiber I i).Nonempty ∧ Function.Injective (codeRestrict C (planeFiber I i : Set F)) := by
    refine ⟨Finset.card_pos.mp (by omega), codeRestrict_injective_of_card hCcard (by omega)⟩
  exact cms_interpolate_dense_pair C hconst I g (planeLight_independent g d hgraph) hg hpq
    (hn p hp).1 (hn q hq).1 (hn p hp).2 (hn q hq).2

set_option maxHeartbeats 350000 in
-- Count the heavy planes once and bound their unpredicted local loss by one.
open scoped Classical in
omit [Field K] in
theorem cms_interpolated_error (g : GridPlane D F → (D → F) → K)
    (f v : (D → F) → K) (d : ℕ)
    (hlight : ∀ h ∈ planeLight g d, ∀ x, x h.1 = h.2 → v x = g h x) :
    distance f v ≤ (𝔼 h, planeError g f h) +
      ((planeHeavy g d).card : ℝ) / ((Fintype.card D : ℝ) * Fintype.card F) := by
  rw [distance, ← plane_mean_eq]
  have hh (h : GridPlane D F) :
      (𝔼 x, mismatch (f (planeProject h x)) (v (planeProject h x))) ≤
        planeError g f h + if h ∈ planeHeavy g d then 1 else 0 := by
    by_cases he : h ∈ planeHeavy g d
    · rw [ite_eq_left he]
      have h₀ : 0 ≤ planeError g f h := expect_nonneg fun x _ => mismatch_nonneg _ _
      have h₁ : (𝔼 x, mismatch (f (planeProject h x)) (v (planeProject h x))) ≤ 1 := by
        rw [← Fintype.expect_const (ι := D → F) (1 : ℝ)]
        exact expect_le_expect fun x _ => mismatch_le_one _ _
      linarith
    · have hl : h ∈ planeLight g d := by
        simp only [planeHeavy, planeLight, mem_filter, mem_univ, true_and, not_le] at he ⊢
        exact he
      rw [ite_eq_right he, add_zero]
      unfold planeError
      exact (expect_congr rfl fun x _ => by
        rw [hlight h hl (planeProject h x) (update_self _ _ _)]).le
  have hcount : (𝔼 h : GridPlane D F, if h ∈ planeHeavy g d then (1 : ℝ) else 0) =
      ((planeHeavy g d).card : ℝ) / ((Fintype.card D : ℝ) * Fintype.card F) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, ← sum_filter]
    simp only [Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [← hcount, ← expect_add_distrib]
  exact expect_le_expect fun h _ => hh h

end Papers.LowTotalDegree.Grid
