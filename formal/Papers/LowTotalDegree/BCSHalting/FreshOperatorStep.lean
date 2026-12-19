module

public import Papers.LowTotalDegree.BCSHalting.FreshCostIdentities
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder

variable {N J G A I S Q : Type*} [Fintype N] [Fintype J] [Fintype G] [Fintype A]
  [Fintype I] [Fintype S] [Fintype Q] [DecidableEq N] [DecidableEq G] [DecidableEq A]

open scoped Classical in
noncomputable def freshJointTrace (law : CommonBlockLaw S Q) (val : S → Q → G → A)
    (table : I → Q → A) (B : S → G → Matrix N N ℂ) (W : I → Matrix N J ℂ) : ℝ :=
  ∑ b, ∑ z, ∑ x, law.joint b z x * ∑ i,
    ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z ∧ val b x g ≠ table i x),
      ((W i)ᴴ * B b g * W i).trace.re

set_option maxHeartbeats 1000000 in
-- The actual fresh check bounds both trace cost and discarded mass on the same columns.
omit [DecidableEq G] in
open scoped Classical in
theorem fresh_operator_step
    (law : CommonBlockLaw S Q) (val : S → Q → G → A) (table : I → Q → A)
    (B : S → G → Matrix N N ℂ) (hB : ∀ b, Comparison.IsPOVM (B b))
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, (∑ b, (law.marginal b x : ℂ) •
        ∑ g ∈ univ.filter (fun g => val b x g = a), B b g) =
      (law.point x : ℂ) • M x a)
    {X : Matrix N N ℂ} (hX : X.PosSemidef)
    (W : I → Matrix N J ℂ) (hW : (X * X - ∑ i, W i * (W i)ᴴ).PosSemidef) :
    ∃ (U : I → Matrix N J ℂ) (W' : Option (Q → A) → Matrix N N ℂ),
      (∀ i, X * U i = W i) ∧ (1 - ∑ i, U i * (U i)ᴴ).PosSemidef ∧
      Ensemble (X * X) W' ∧
      (∀ f, W' (some f) = ∑ z, (law.point z : ℂ) •
        ∑ i ∈ univ.filter (fun i => table i = f),
        (X * CFC.sqrt (M z (table i z)) * U i) * (X * CFC.sqrt (M z (table i z)) * U i)ᴴ) ∧
      let s := ∑ i, (abstainingCosts law.point M (some (table i)) * (W i * (W i)ᴴ)).trace.re
      let s' := ∑ f, (abstainingCosts law.point M (some f) * W' (some f)).trace.re
      let e := blockDefect law.point M X
      let lost := ∑ z, law.point z * ∑ i, ∑ a,
        if a ≠ table i z then rectSquare (X * CFC.sqrt (M z a) * U i) else 0
      √s' ≤ √(s - freshJointTrace law val table B W) + 2 * √(2 * e) ∧
        √lost ≤ √s + √(2 * e) := by
  classical
  obtain ⟨U, W', hUW, hU, hW', hform⟩ :=
    fresh_point_update law.point law.point_nonneg law.point_total M hM W hX hW table
      (fun f x => f x)
  refine ⟨U, W', hUW, hU, hW', fun f => by
    rw [hform]
    refine sum_congr rfl fun z _ => congrArg ((law.point z : ℂ) • ·) ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl), ?_⟩
  dsimp only
  let V (b : S) := Dilation.naimarkV (B b)
  let E (b : S) (x : Q) (a : A) := groupedE (N := N) (val b x) a
  have hV (b : S) : (V b)ᴴ * V b = 1 := (Dilation.naimark (hB b)).1
  have hE (b x a) : (E b x a).IsHermitian := groupedE_adjoint (val b x) a
  have hE₂ (b x a) : E b x a * E b x a = E b x a := groupedE_sq (val b x) a
  have hEc (b x) : (∑ a, E b x a) = 1 := groupedE_complete (val b x)
  have hVE (x a) : ∑ b, (law.marginal b x : ℂ) • ((V b)ᴴ * E b x a * V b) =
      (law.point x : ℂ) • M x a := by
    simpa only [V, E, groupedE_compress (val _ x) a (hB _)] using havg x a
  have hl := fresh_lost_norm law table U hU hX.isHermitian V hV E hE hE₂ M hM hVE
  have hm := fresh_marginal_projected_cost law table V E hE hE₂ M hM hVE W
  simp only [Matrix.mul_assoc, hUW] at hl
  simp only [Matrix.mul_assoc] at hm ⊢
  rw [hm] at hl
  refine ⟨?_, hl⟩
  have ht := fresh_two_leg_norm law table U hU hX.isHermitian V hV E hE hE₂ hEc M hM hVE
  dsimp only at ht
  let C (z : Q) (i : I) := X * CFC.sqrt (M z (table i z)) * U i
  rw [fresh_independent_cost law table V hV M hM C] at ht
  have htrace (z : Q) :
      (∑ f : Q → A, ∑ i ∈ univ.filter (fun i => table i = f),
        (abstainingCosts law.point M (some f) * (C z i * (C z i)ᴴ)).trace.re) =
      ∑ i, (abstainingCosts law.point M (some (table i)) * (C z i * (C z i)ᴴ)).trace.re := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (table i)]
    · simp
    · intro f _ hf; simp [Ne.symm hf]
    · simp
  have hcost :
      (∑ f, (abstainingCosts law.point M (some f) * W' (some f)).trace.re) =
      ∑ z, law.point z * ∑ i,
        (abstainingCosts law.point M (some (table i)) * (C z i * (C z i)ᴴ)).trace.re := by
    simp only [hform,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by
      rw [← Finset.mul_sum]
      congr 1
      refine Eq.trans ?_ (htrace z)
      exact sum_congr rfl fun f _ => sum_congr (by ext i; simp) (fun _ _ => rfl)
  rw [← hcost] at ht
  have hsingle (b x i) : (∑ a, if a ≠ table i x then rectSquare (E b x a * V b * W i) else 0) =
      ∑ g ∈ univ.filter (fun g => val b x g ≠ table i x),
          ((W i)ᴴ * B b g * W i).trace.re := by
    have hid : groupedE (N := N) (fun _ : G => table i x) (table i x) = 1 := by
      simp [groupedE, Matrix.diagonal_one]
    simpa only [hid, Matrix.one_mul, Matrix.mul_assoc, E, V, true_and] using
      grouped_accept_error_mass (B b) (hB b) (W i) (fun _ => table i x) (val b x)
        (table i x) (table i x)
  have hs :
      (∑ b, ∑ x, law.marginal b x * ∑ i,
        ∑ g ∈ univ.filter (fun g => val b x g ≠ table i x),
          ((W i)ᴴ * B b g * W i).trace.re) =
      ∑ i, (abstainingCosts law.point M (some (table i)) * (W i * (W i)ᴴ)).trace.re := by
    rw [← hm, sum_comm]
    simp only [← Matrix.mul_assoc, hsingle]
  have hpair (b z x i) :
      (∑ a, if a ≠ table i x then
        rectSquare (E b x a * (E b z (table i z) * V b * X * U i)) else 0) =
      ∑ g ∈ univ.filter (fun g => val b z g = table i z ∧ val b x g ≠ table i x),
        ((W i)ᴴ * B b g * W i).trace.re := by
    simpa only [Matrix.mul_assoc, hUW, E, V] using
      grouped_accept_error_mass (B b) (hB b) (W i) (val b z) (val b x) (table i z) (table i x)
  simp only [freshLossNorm, hpair] at ht
  rw [accept_error_complement law val table (
    fun b i g => ((W i)ᴴ * B b g * W i).trace.re), hs] at ht
  exact ht

end Papers.LowTotalDegree.BCSHalting
