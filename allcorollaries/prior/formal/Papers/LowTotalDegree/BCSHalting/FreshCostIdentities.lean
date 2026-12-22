module

public import Papers.LowTotalDegree.BCSHalting.FreshTwoLeg
public import Papers.LowTotalDegree.RevisedTensor.DilationGrouping
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting

open Matrix Finset RevisedTensor
open scoped MatrixOrder ComplexOrder

variable {N J G A : Type*} [Fintype N] [Fintype J] [Fintype G] [Fintype A]
  [DecidableEq N] [DecidableEq G] [DecidableEq A]

omit [Fintype A] [DecidableEq A] [DecidableEq N] [DecidableEq G] in
theorem projection_rectSquare (E : Matrix (N × G) (N × G) ℂ)
    (hE : E.IsHermitian) (hE₂ : E * E = E) (W : Matrix (N × G) J ℂ) :
    rectSquare (E * W) = (Wᴴ * E * W).trace.re := by
  simp only [rectSquare, Matrix.conjTranspose_mul, hE.eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E E, hE₂]

omit [Fintype A] [DecidableEq A] in
theorem fine_mask_mass
    (B : G → Matrix N N ℂ) (hB : Comparison.IsPOVM B) (W : Matrix N J ℂ)
    (keep : G → Prop) [DecidablePred keep] :
    rectSquare (diagonal (fun j : N × G => if keep j.2 then (1 : ℂ) else 0) *
        Dilation.naimarkV B * W) =
      ∑ g ∈ univ.filter keep, (Wᴴ * B g * W).trace.re := by
  let E : Matrix (N × G) (N × G) ℂ := diagonal fun j => if keep j.2 then 1 else 0
  have hh : E.IsHermitian := by
    change Eᴴ = E
    rw [show E = _ from rfl, diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : keep j.2 <;> simp [h]
  have he : E * E = E := by
    simp only [E, diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : keep j.2 <;> simp [h]
  have hs : E = ∑ g ∈ univ.filter keep, Dilation.naimarkE (n := N) g := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases h : keep i.2 <;> simp [E, Dilation.naimarkE, Matrix.sum_apply, h]
    · simp [E, Dilation.naimarkE, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]
  have hc : (Dilation.naimarkV B)ᴴ * E * Dilation.naimarkV B =
      ∑ g ∈ univ.filter keep, B g := by
    rw [hs, Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun g _ => (Dilation.naimark hB).2.2.2 g
  change rectSquare (E * Dilation.naimarkV B * W) = _
  rw [Matrix.mul_assoc, projection_rectSquare E hh he]
  simp only [Matrix.conjTranspose_mul]
  have h : Wᴴ * (Dilation.naimarkV B)ᴴ * E * (Dilation.naimarkV B * W) =
      Wᴴ * ((Dilation.naimarkV B)ᴴ * E * Dilation.naimarkV B) * W := by
    simp only [Matrix.mul_assoc]
  rw [h, hc]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

set_option maxHeartbeats 550000 in
-- Diagonal matrix masks elaborate at the product index type.
open scoped Classical in
theorem grouped_accept_error_mass
    (B : G → Matrix N N ℂ) (hB : Comparison.IsPOVM B) (W : Matrix N J ℂ)
    (z x : G → A) (c d : A) :
    (∑ a, if a ≠ d then
      rectSquare (groupedE x a * (groupedE z c * Dilation.naimarkV B * W)) else 0) =
      ∑ g ∈ univ.filter (fun g => z g = c ∧ x g ≠ d), (Wᴴ * B g * W).trace.re := by
  have hp (a : A) : groupedE (N := N) x a * groupedE z c =
      diagonal (fun j : N × G => if x j.2 = a ∧ z j.2 = c then (1 : ℂ) else 0) := by
    simp only [groupedE, diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hx : x j.2 = a <;> by_cases hz : z j.2 = c <;> simp [hx, hz]
  have hnorm (a : A) :
      rectSquare (groupedE x a * (groupedE z c * Dilation.naimarkV B * W)) =
      ∑ g ∈ univ.filter (fun g => x g = a ∧ z g = c), (Wᴴ * B g * W).trace.re := by
    simp only [← Matrix.mul_assoc, hp]
    exact fine_mask_mass B hB W (fun g => x g = a ∧ z g = c)
  simp only [hnorm, sum_filter]
  have hf (a : A) (g : G) :
      (if a ≠ d then (if x g = a ∧ z g = c then (Wᴴ * B g * W).trace.re else 0) else 0) =
      if x g = a ∧ z g = c ∧ x g ≠ d then (Wᴴ * B g * W).trace.re else 0 := by
    by_cases h : x g = a
    · subst a; by_cases hz : z g = c <;> by_cases hd : x g = d <;> simp [hz, hd]
    · simp [h]
  rw [show (∑ a, if a ≠ d then ∑ g, if x g = a ∧ z g = c then
      (Wᴴ * B g * W).trace.re else 0 else 0) = ∑ a, ∑ g,
        if x g = a ∧ z g = c ∧ x g ≠ d then (Wᴴ * B g * W).trace.re else 0 by
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ≠ d
    · rw [ite_eq_left h]
      exact sum_congr rfl fun g _ => by simpa only [ite_eq_left h] using hf a g
    · rw [ite_eq_right h]
      symm
      exact sum_eq_zero fun g _ => by simpa only [ite_eq_right h] using (hf a g).symm]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (x g)]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

omit [Fintype G] [DecidableEq G] [DecidableEq A] in
open scoped Classical in
theorem fresh_independent_cost {H I S Q : Type*}
    [Fintype H] [Fintype I] [Fintype S] [Fintype Q]
    (law : CommonBlockLaw S Q) (table : I → Q → A)
    (V : S → Matrix H N ℂ) (hV : ∀ b, (V b)ᴴ * V b = 1)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (W : Q → I → Matrix N J ℂ) :
    freshLossNorm law table (fun b z x i a => V b * CFC.sqrt (M x a) * W z i) =
      ∑ z, law.point z * ∑ i,
        (abstainingCosts law.point M (some (table i)) * (W z i * (W z i)ᴴ)).trace.re := by
  let D (z : Q) (i : I) := W z i * (W z i)ᴴ
  have hm (x : Q) (a : A) (Y : Matrix N J ℂ) :
      rectSquare (CFC.sqrt (M x a) * Y) = (M x a * (Y * Yᴴ)).trace.re := by
    have hh : (CFC.sqrt (M x a)).IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
    rw [rectSquare, Matrix.conjTranspose_mul, hh.eq,
      Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc (CFC.sqrt (M x a)),
      CFC.sqrt_mul_sqrt_self _ ((hM x).1 a).nonneg, Matrix.trace_mul_comm Yᴴ, Matrix.mul_assoc]
  have ha (z x i) :
      (∑ a, if a ≠ table i x then (M x a * D z i).trace.re else 0) =
        ((1 - M x (table i x)) * D z i).trace.re := by
    have hh := sum_filter_add_sum_filter_not univ (fun a => a ≠ table i x)
      (fun a => (M x a * D z i).trace.re)
    simp only [not_not, sum_filter, Finset.sum_ite_eq', mem_univ, ite_true,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, (hM x).2] at hh
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith only [hh]
  have hsum (z i) :
      (∑ x, law.point x * ((1 - M x (table i x)) * D z i).trace.re) =
        (abstainingCosts law.point M (some (table i)) * D z i).trace.re := by
    simp only [abstainingCosts, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, law.point_total, one_mul, Matrix.sum_mul,
      Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
  have hv (b z x i a) : rectSquare (V b * CFC.sqrt (M x a) * W z i) =
      (M x a * D z i).trace.re := by
    rw [Matrix.mul_assoc, rectSquare_isometry_left _ (hV b), hm]
  simp only [freshLossNorm, hv, ha]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul, law.independent, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hsum z i

omit [Fintype N] [Fintype J] [Fintype A] [DecidableEq N] [DecidableEq G] in
open scoped Classical in
theorem accept_error_complement {S Q I : Type*} [Fintype S] [Fintype Q] [Fintype I]
    (law : CommonBlockLaw S Q) (val : S → Q → G → A) (table : I → Q → A)
    (m : S → I → G → ℝ) :
    (∑ b, ∑ z, ∑ x, law.joint b z x * ∑ i,
      ∑ g ∈ univ.filter (fun g => val b z g = table i z ∧ val b x g ≠ table i x), m b i g) =
    (∑ b, ∑ x, law.marginal b x * ∑ i,
      ∑ g ∈ univ.filter (fun g => val b x g ≠ table i x), m b i g) -
    (∑ b, ∑ z, ∑ x, law.joint b z x * ∑ i,
      ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z ∧ val b x g ≠ table i x), m b i g) := by
  have h (b z x i) :
      (∑ g ∈ univ.filter (fun g => val b z g = table i z ∧ val b x g ≠ table i x), m b i g) =
      (∑ g ∈ univ.filter (fun g => val b x g ≠ table i x), m b i g) -
      ∑ g ∈ univ.filter (fun g => val b z g ≠ table i z ∧ val b x g ≠ table i x), m b i g := by
    simp only [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases hz : val b z g = table i z <;> by_cases hx : val b x g = table i x <;> simp [hz, hx]
  simp only [h, Finset.sum_sub_distrib, mul_sub, joint_avg_second]

omit [Fintype G] [DecidableEq G] in
open scoped Classical in
theorem fresh_marginal_projected_cost {H I S Q : Type*}
    [Fintype H] [Fintype I] [Fintype S] [Fintype Q]
    (law : CommonBlockLaw S Q) (table : I → Q → A)
    (V : S → Matrix H N ℂ) (E : S → Q → A → Matrix H H ℂ)
    (hE : ∀ b x a, (E b x a).IsHermitian)
    (hE₂ : ∀ b x a, E b x a * E b x a = E b x a)
    (M : Q → A → Matrix N N ℂ) (hM : ∀ x, Comparison.IsPOVM (M x))
    (havg : ∀ x a, ∑ b, (law.marginal b x : ℂ) • ((V b)ᴴ * E b x a * V b) =
      (law.point x : ℂ) • M x a)
    (W : I → Matrix N J ℂ) :
    (∑ x, ∑ b, law.marginal b x * ∑ i, ∑ a,
      if a ≠ table i x then rectSquare (E b x a * V b * W i) else 0) =
      ∑ i, (abstainingCosts law.point M (some (table i)) * (W i * (W i)ᴴ)).trace.re := by
  let D (i : I) := W i * (W i)ᴴ
  have htrace (b x a i) : rectSquare (E b x a * V b * W i) =
      (((V b)ᴴ * E b x a * V b) * D i).trace.re := by
    simp only [rectSquare, Matrix.conjTranspose_mul, (hE b x a).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E b x a) (E b x a), hE₂, ← Matrix.mul_assoc (V b)ᴴ]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (W i)ᴴ]
    simp only [D, Matrix.mul_assoc]
  have hs (x a i) :
      (∑ b, law.marginal b x * (((V b)ᴴ * E b x a * V b) * D i).trace.re) =
        law.point x * (M x a * D i).trace.re := by
    have hh := weighted_sandwich_trace (fun b => law.marginal b x) (fun b => (V b)ᴴ * E b x a * V b)
      (1 : Matrix N N ℂ) (D i)
    rw [havg] at hh
    simpa only [Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul] using hh
  have hc (x i) :
      (∑ a, if a ≠ table i x then (M x a * D i).trace.re else 0) =
        ((1 - M x (table i x)) * D i).trace.re := by
    have hh := sum_filter_add_sum_filter_not univ (fun a => a ≠ table i x)
      (fun a => (M x a * D i).trace.re)
    simp only [not_not, sum_filter, Finset.sum_ite_eq', mem_univ, ite_true,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, (hM x).2] at hh
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith only [hh]
  have he (x i) :
      (∑ a, ∑ b, law.marginal b x *
        (if a ≠ table i x then (((V b)ᴴ * E b x a * V b) * D i).trace.re else 0)) =
        law.point x * ((1 - M x (table i x)) * D i).trace.re := by
    rw [← hc, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ≠ table i x
    · simp only [ite_eq_left h, hs]
    · simp only [ite_eq_right h, mul_zero, sum_const_zero]
  simp only [htrace, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ x, ∑ a, ∑ b, law.marginal b x *
        (if a ≠ table i x then (((V b)ᴴ * E b x a * V b) * D i).trace.re else 0) := by
      rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset Q))]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm (s := (univ : Finset S)) (t := (univ : Finset I))]
      refine sum_congr rfl fun i _ => ?_
      exact sum_comm
    _ = _ := by
      simp only [he, abstainingCosts, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, law.point_total, one_mul,
        Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        Complex.re_sum, Complex.re_ofReal_mul, D]

end Papers.LowTotalDegree.BCSHalting
