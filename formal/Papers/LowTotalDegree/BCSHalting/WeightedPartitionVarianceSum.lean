module

public import Papers.LowTotalDegree.BCSHalting.WeightedPartitionFixed
import Mathlib.Tactic

/-! Sum the existing local held-block variance estimate over an arbitrary
finite labeled partition. The conditional mean supplies literally
block-constant representatives without a projection-generation argument. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedPartitionVarianceSum

open Finset WeightedAlmostErgodic WeightedCoareaEnergy WeightedPartitionFixed
open WeightedCutBoundary WeightedCutGlobal WeightedCutGreedy WeightedCutIteration
open HeldRestrictedKernel WeightedRestrictedBoundary HeldWalkError
open scoped BigOperators

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def bits (label : X → J) (j : J) (x : X) : Bool := decide (label x = j)

omit [DecidableEq X] [Fintype J] in
theorem cutMass_bits (μ : X → ℝ) (l : X → J) (j : J) :
    cutMass μ (bits l j) = mass μ (fiber l j) := by
  simp [cutMass, bits, mass, fiber, sum_filter]

theorem held_energy_eq (μ : X → ℝ) (w : X → X → ℝ) (B : X → Bool) (f : X → ℝ) :
    energy (heldWeight μ w B) f = energy (restricted w B) f / cutMass μ B := by
  unfold energy
  have h (x y : X) : heldWeight μ w B x y * (f x - f y) ^ 2 =
      restricted w B x y * (f x - f y) ^ 2 / cutMass μ B := by
    by_cases he : x = y
    · subst y; simp
    · simp only [heldWeight, he, and_false, ite_false, add_zero]
      rw [div_mul_eq_mul_div]
  simp_rw [h, ← sum_div]
  ring

omit [DecidableEq X] in
theorem sum_fibers (l : X → J) (a : X → J → ℝ) :
    (∑ j, ∑ x, if l x = j then a x j else 0) = ∑ x, a x (l x) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

omit [DecidableEq X] in
theorem sum_blockMass (μ : X → ℝ) (l : X → J) :
    ∑ j, cutMass μ (bits l j) = ∑ x, μ x := by
  simpa only [cutMass, bits, decide_eq_true_eq] using sum_fibers l (fun x _ => μ x)

omit [DecidableEq X] in
theorem sum_restricted_energy_le (w : X → X → ℝ) (l : X → J) (f : X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) :
    (∑ j, energy (restricted w (bits l j)) f) ≤ energy w f := by
  simp only [energy, ← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases h : l x = l y
  · simp [restricted, bits, h]
  · apply (sum_eq_zero (fun j _ => ?_)).trans_le (hw x y)
    simp only [restricted, bits, decide_eq_true_eq]
    rw [ite_eq_right (fun hxy => h (hxy.1.trans hxy.2.symm))]

omit [DecidableEq X] in
theorem bounded_mean (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ x, μ x * f x| ≤ 1 := by
  calc
    _ ≤ ∑ x, |μ x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, μ x := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hμ x)]
      exact (mul_le_mul_of_nonneg_left (hf x) (hμ x)).trans_eq (mul_one _)
    _ = _ := h1

omit [Fintype J] in
theorem expand_bits (μ : X → ℝ) (w : X → X → ℝ) (l : X → J) (j : J) (c : ℝ)
    (h : Expands μ (fun A => boundary w (cutBits A)) c (fiber l j))
    (s : X → Bool) (hs : ∀ x, s x = true → bits l j x = true)
    (hp : 0 < cutMass μ s) (hh : cutMass μ s ≤ cutMass μ (bits l j) / 2) :
    c * cutMass μ s ≤ boundary w s := by
  let S := univ.filter fun x => s x = true
  have hS : cutBits S = s := by
    funext x
    cases hx : s x <;> simp [S, cutBits, hx]
  have hm : mass μ S = cutMass μ s := by simp [S, mass, cutMass, sum_filter]
  have hsub : S ⊆ fiber l j := by
    intro x hx
    have h' : l x = j := by simpa only [bits, decide_eq_true_eq] using hs x (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, h'⟩
  simpa only [hS, hm] using
    h _ hsub (hm.symm ▸ hp) (by simpa only [hm, ← cutMass_bits] using hh)

set_option maxHeartbeats 650000 in
-- This sum simultaneously elaborates the local normalized variance and global fiber identities.
/-- Uniform squared-distance bound to the conditional block means, with
an exceptional block assigned zero. -/
theorem approximate_by_means (μ : X → ℝ) (w : X → X → ℝ) (l : X → J) (e : J)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hr : ∀ x, ∑ y, w x y = μ x)
    (c : ℝ) (hc : 0 < c)
    (hExp : ∀ j ≠ e, Expands μ (fun A => boundary w (cutBits A)) c (fiber l j))
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ a : J → ℝ, (∀ j, |a j| ≤ 1) ∧
      (∑ x, μ x * (f x - a (l x)) ^ 2) ≤
        cutMass μ (bits l e) +
          (Real.sqrt (2 * energy w f) + 4 * ∑ j, boundary w (bits l j)) / c := by
  let M j := cutMass μ (bits l j)
  let V j := energy (restricted w (bits l j)) f
  let B j := boundary w (bits l j)
  let a j := if j = e then 0 else ∑ x, restrMass μ (bits l j) x * f x
  have hM (j : J) : 0 ≤ M j := cutMass_nonneg _ _ hμ
  have hV (j : J) : 0 ≤ V j :=
    energy_nonneg _ _ (fun x y => by unfold restricted; split <;> first | exact hw x y | rfl)
  have hB (j : J) : 0 ≤ B j := sum_nonneg fun x _ =>
    sum_nonneg fun y _ => ite_nonneg (hw x y) le_rfl
  have hzero (j : J) (hj : M j = 0) (x : X) (hx : l x = j) : μ x = 0 := by
    apply le_antisymm _ (hμ x)
    calc
      μ x = (if bits l j x = true then μ x else 0) := by simp [bits, hx]
      _ ≤ M j := by
        unfold M cutMass
        exact single_le_sum
          (fun y _ => ite_nonneg (p := bits l j y = true) (hμ y) le_rfl) (mem_univ x)
      _ = 0 := hj
  have hNorm (j : J) : |a j| ≤ 1 := by
    by_cases he : j = e
    · simp [a, he]
    by_cases hp : 0 < M j
    · simp only [a, ite_eq_right he]
      exact bounded_mean _ (restrMass_nonneg _ _ hμ hp) (restrMass_sum _ _ hp) f hf
    · have hZ := le_antisymm (le_of_not_gt hp) (hM j)
      simp [a, he, restrMass, show cutMass μ (bits l j) = 0 from hZ]
  let d j := ∑ x, if l x = j then μ x * (f x - a j) ^ 2 else 0
  have hLoc (j : J) :
      c * d j ≤ (if j = e then c * M e else 0) +
        Real.sqrt (M j) * Real.sqrt (2 * V j) + 4 * B j := by
    by_cases he : j = e
    · subst j
      have hd : d e ≤ M e := by
        unfold d M cutMass
        refine sum_le_sum fun x _ => ?_
        by_cases hx : l x = e
        · simp only [hx, bits, decide_eq_true_eq, ite_true, a, sub_zero]
          conv_rhs => rw [← mul_one (μ x)]
          apply mul_le_mul_of_nonneg_left _ (hμ x)
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
        · simp [hx, bits]
      have hn : 0 ≤ Real.sqrt (M e) * Real.sqrt (2 * V e) := by positivity
      have hb : 0 ≤ 4 * B e := mul_nonneg (by norm_num) (hB e)
      simp only [ite_true]
      linarith only [mul_le_mul_of_nonneg_left hd hc.le, hn, hb]
    by_cases hp : 0 < M j
    · have hloc := held_variance μ w (bits l j) hμ hw hs hr hp hc.le f hf
        (expand_bits μ w l j c (hExp j he))
      rw [held_energy_eq] at hloc
      have hd : M j * variance (restrMass μ (bits l j)) f = d j := by
        unfold variance d
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : l x = j
        · simp only [a, ite_eq_right he, hx, ite_true, restrMass, bits, decide_eq_true_eq]
          change M j * (μ x / M j * _) = _
          field_simp [hp.ne']
        · simp [hx, restrMass, bits]
      have heq :
          M j * Real.sqrt (2 * (V j / M j)) = Real.sqrt (M j) * Real.sqrt (2 * V j) := by
        rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg (by norm_num) (hV j))]
        have hS : Real.sqrt (M j) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
        field_simp
        rw [Real.sq_sqrt hp.le]
        ring
      have hb : M j * (4 * (B j / M j)) = 4 * B j := by field_simp [hp.ne']
      have h := mul_le_mul_of_nonneg_left hloc hp.le
      change M j * (c * _) ≤ M j * (Real.sqrt (2 * (V j / M j)) + 4 * (B j / M j)) at h
      rw [mul_add, heq, hb, mul_left_comm, hd] at h
      simpa only [ite_eq_right he, zero_add] using h
    · have hZ := le_antisymm (le_of_not_gt hp) (hM j)
      have hD : d j = 0 := sum_eq_zero fun x _ => by
        by_cases hx : l x = j
        · simp [hx, hzero j hZ x hx]
        · simp [hx]
      simp only [ite_eq_right he, hD, mul_zero, zero_add]
      exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (hB j))
  have hSum := sum_le_sum (fun j (_ : j ∈ univ) => hLoc j)
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] at hSum
  have hCS := Real.sum_sqrt_mul_sqrt_le (univ : Finset J) hM
    (fun j => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hV j))
  have hCS' : (∑ j, Real.sqrt (M j) * Real.sqrt (2 * V j)) ≤ Real.sqrt (2 * energy w f) := by
    have hm : ∑ j, M j = 1 := (sum_blockMass μ l).trans h1
    rw [hm, Real.sqrt_one, one_mul, ← mul_sum] at hCS
    exact hCS.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sum_restricted_energy_le w l f hw) (by norm_num)))
  have hD : (∑ j, d j) = ∑ x, μ x * (f x - a (l x)) ^ 2 :=
    sum_fibers l (fun x j => μ x * (f x - a j) ^ 2)
  rw [hD] at hSum
  refine ⟨a, hNorm, ?_⟩
  have hh : (∑ x, μ x * (f x - a (l x)) ^ 2) - M e ≤
      (Real.sqrt (2 * energy w f) + 4 * ∑ j, B j) / c := by
    apply (le_div_iff₀ hc).2
    linarith only [hSum, hCS']
  linarith only [hh]

end Papers.LowTotalDegree.BCSHalting.WeightedPartitionVarianceSum
