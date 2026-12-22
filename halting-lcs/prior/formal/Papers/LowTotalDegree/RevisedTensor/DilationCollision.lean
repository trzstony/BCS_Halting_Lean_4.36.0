module

public import Papers.LowTotalDegree.RevisedTensor.DilationGrouping
import Mathlib.Tactic

/-! The ideal part of (M3): a conditional collision bound on matrix entries. -/

@[expose] public section

namespace Papers.LowTotalDegree.RevisedTensor

open Matrix Finset

variable {N G A S Q : Type*} [Fintype N] [Fintype G] [Fintype A]
  [Fintype S] [Fintype Q] [DecidableEq A] [DecidableEq N] [DecidableEq G]

omit [Fintype S] [Fintype Q] in
/-- On each matrix entry there is just one eligible triple of answers. -/
theorem grouped_pair_entry_sum (f h : G → A)
    (Y : Matrix (N × G) (N × G) ℂ) (i j : N × G) :
    (∑ a : A, ∑ b : A, ∑ c : A, if b ≠ c then Complex.normSq
      ((groupedE (N := N) h b * groupedE f a * Y * (groupedE h c * groupedE f a)ᴴ
        : Matrix (N × G) (N × G) ℂ) i j)
      else 0) =
      if f i.2 = f j.2 ∧ h i.2 ≠ h j.2 then Complex.normSq (Y i j) else 0 := by
  classical
  simp only [groupedE_pair_sandwich]
  rw [Finset.sum_eq_single (f i.2)]
  · rw [Finset.sum_eq_single (h i.2)]
    · rw [Finset.sum_eq_single (h j.2)]
      · by_cases hf : f i.2 = f j.2 <;> by_cases hh : h i.2 = h j.2 <;>
          simp [hf, hh, eq_comm]
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

omit [Fintype S] [Fintype Q] in
/-- The one-point ideal mass is the squared mass of disagreeing entries. -/
theorem grouped_single_entry_sum (h : G → A)
    (Y : Matrix (N × G) (N × G) ℂ) (i j : N × G) :
    (∑ b : A, ∑ c : A, if b ≠ c then Complex.normSq
      ((groupedE (N := N) h b * Y * groupedE h c : Matrix (N × G) (N × G) ℂ) i j) else 0) =
      if h i.2 ≠ h j.2 then Complex.normSq (Y i j) else 0 := by
  classical
  simp only [groupedE_sandwich]
  rw [Finset.sum_eq_single (h i.2)]
  · rw [Finset.sum_eq_single (h j.2)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [Fintype G] [Fintype A] [Fintype S] [DecidableEq N] [DecidableEq G] in
/-- Multiply the conditional bound by the fixed fine squared mass. No independence
within the block is needed. -/
theorem ideal_entry_collision (p : Q → ℝ) (f : Q → G → A) (z : Q) (g k : G)
    {w : ℝ} (hw : 0 ≤ w)
    (hm : f z g ≠ f z k → (∑ x, if f x g = f x k then p x else 0) ≤
      (∑ x, p x) / 2) :
    (∑ x, p x * (if f x g = f x k ∧ f z g ≠ f z k then w else 0)) ≤
      (∑ x, p x) / 2 * (if f z g ≠ f z k then w else 0) := by
  classical
  by_cases hz : f z g = f z k
  · simp [hz]
  · have he : (∑ x, p x * (if f x g = f x k ∧ f z g ≠ f z k then w else 0)) =
        (∑ x, if f x g = f x k then p x else 0) * w := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun x _ => by
        by_cases hx : f x g = f x k <;> simp [hx, hz]
    have hb := mul_le_mul_of_nonneg_right (hm hz) hw
    rw [he, ite_eq_left hz]
    exact hb

private theorem moveWeighted {U V : Type*} [Fintype U] [Fintype V]
    (r : U → ℝ) (v : U → V → ℝ) :
    (∑ u, r u * ∑ k, v u k) = ∑ k, ∑ u, r u * v u k := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem iteSumReal {U : Type*} [Fintype U] (P : Prop) [Decidable P] (v : U → ℝ) :
    (if P then ∑ u, v u else 0) = ∑ u, if P then v u else 0 := by
  split <;> simp_all

set_option backward.isDefEq.respectTransparency false in
omit [Fintype S] in
/-- Sum the conditional bound over every fine entry of the fixed block lift. -/
theorem ideal_block_collision (p : Q → ℝ) (f : Q → G → A) (z : Q)
    (Y : Matrix (N × G) (N × G) ℂ)
    (hm : ∀ g k, f z g ≠ f z k →
      (∑ x, if f x g = f x k then p x else 0) ≤ (∑ x, p x) / 2) :
    (∑ x, p x * ∑ a : A, ∑ b : A, ∑ c : A, if b ≠ c then
      rectSquare (groupedE (N := N) (f z) b * groupedE (f x) a * Y *
        (groupedE (f z) c * groupedE (f x) a)ᴴ) else 0) ≤
      (∑ x, p x) / 2 *
      ∑ b : A, ∑ c : A, if b ≠ c then
        rectSquare (groupedE (N := N) (f z) b * Y * groupedE (f z) c) else 0 := by
  classical
  have hpair (x : Q) :
      (∑ a : A, ∑ b : A, ∑ c : A, if b ≠ c then
        rectSquare (groupedE (N := N) (f z) b * groupedE (f x) a * Y *
          (groupedE (f z) c * groupedE (f x) a)ᴴ) else 0) =
        ∑ j : N × G, ∑ i : N × G,
          if f x i.2 = f x j.2 ∧ f z i.2 ≠ f z j.2 then Complex.normSq (Y i j)
          else 0 := by
    let v (a b c : A) (j i : N × G) := if b ≠ c then Complex.normSq
      ((groupedE (N := N) (f z) b * groupedE (f x) a * Y *
        (groupedE (f z) c * groupedE (f x) a)ᴴ : Matrix (N × G) (N × G) ℂ) i j)
      else 0
    simp only [rectSquare_entries, iteSumReal, ← grouped_pair_entry_sum (f x) (f z) Y]
    change (∑ a, ∑ b, ∑ c, ∑ j, ∑ i, v a b c j i) = ∑ j, ∑ i, ∑ a, ∑ b, ∑ c, v a b c j i
    calc
      _ = ∑ a, ∑ b, ∑ j, ∑ c, ∑ i, v a b c j i :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ b, ∑ c, ∑ i, v a b c j i :=
        sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ c, ∑ i, v a b c j i := Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, ∑ i, ∑ c, v a b c j i :=
        sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ i, ∑ b, ∑ c, v a b c j i :=
        sum_congr rfl fun j _ => sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun j _ => Finset.sum_comm
  have hsingle :
      (∑ b : A, ∑ c : A, if b ≠ c then
        rectSquare (groupedE (N := N) (f z) b * Y * groupedE (f z) c) else 0) =
          ∑ j : N × G, ∑ i : N × G,
            if f z i.2 ≠ f z j.2 then Complex.normSq (Y i j) else 0 := by
    let v (b c : A) (j i : N × G) := if b ≠ c then Complex.normSq
      ((groupedE (N := N) (f z) b * Y * groupedE (f z) c : Matrix (N × G) (N × G) ℂ) i j)
      else 0
    simp only [rectSquare_entries, iteSumReal, ← grouped_single_entry_sum (f z) Y]
    change (∑ b, ∑ c, ∑ j, ∑ i, v b c j i) = ∑ j, ∑ i, ∑ b, ∑ c, v b c j i
    calc
      _ = ∑ b, ∑ j, ∑ c, ∑ i, v b c j i := sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ j, ∑ b, ∑ c, ∑ i, v b c j i := Finset.sum_comm
      _ = ∑ j, ∑ b, ∑ i, ∑ c, v b c j i :=
        sum_congr rfl fun j _ => sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := sum_congr rfl fun j _ => Finset.sum_comm
  simp only [hpair, hsingle]
  rw [moveWeighted, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [moveWeighted, Finset.mul_sum]
  exact sum_le_sum fun i _ => ideal_entry_collision p f z i.2 j.2
    (Complex.normSq_nonneg _) (hm _ _)

/-- The common-block comparison for a list of matrices lifted by each block's
actual Naimark isometry. The weights are the original joint masses. -/
theorem ideal_naimark_list_collision {I : Type*} [Fintype I]
    (p : S → Q → Q → ℝ) (f : S → Q → G → A)
    (B : S → G → Matrix N N ℂ) (W : I → Matrix N N ℂ)
    (hm : ∀ s z g k, f s z g ≠ f s z k →
      (∑ x, if f s x g = f s x k then p s z x else 0) ≤ (∑ x, p s z x) / 2) :
    let Y : S → I → Matrix (N × G) (N × G) ℂ :=
      fun s i => Dilation.naimarkV (B s) * W i * (Dilation.naimarkV (B s))ᴴ
    (∑ s, ∑ z, ∑ i, ∑ x, p s z x * ∑ a : A, ∑ b : A, ∑ c : A, if b ≠ c then
      rectSquare (groupedE (N := N) (f s z) b * groupedE (f s x) a * Y s i *
        (groupedE (f s z) c * groupedE (f s x) a)ᴴ) else 0) ≤
      ∑ s, ∑ z, ∑ i, ((∑ x, p s z x) / 2) *
        ∑ b : A, ∑ c : A, if b ≠ c then
          rectSquare (groupedE (N := N) (f s z) b * Y s i * groupedE (f s z) c) else 0 := by
  dsimp only
  exact sum_le_sum fun s _ => sum_le_sum fun z _ => sum_le_sum fun i _ =>
    ideal_block_collision (p s z) (f s) z _ (hm s z)

omit [Fintype N] [Fintype G] [Fintype A] [Fintype S] [Fintype Q]
  [DecidableEq N] [DecidableEq G] [DecidableEq A] in
/-- Recover the comparison of restricted norms from a bound on the difference. -/
theorem rectSquare_masked_compare {T K H J : Type*}
    [Fintype T] [Finite K] [Fintype H] [Fintype J]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (keep : T → Finset K)
    (F G : T → K → Matrix H J ℂ) :
    √(∑ t, p t * ∑ k ∈ keep t, rectSquare (F t k)) ≤
      √(∑ t, p t * ∑ k ∈ keep t, rectSquare (G t k)) +
      √(∑ t, p t * ∑ k ∈ keep t, rectSquare (F t k - G t k)) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let mask (D : T → K → Matrix H J ℂ) (t : T) (k : K) :=
    if k ∈ keep t then D t k else 0
  have hm (D : T → K → Matrix H J ℂ) (t : T) :
      (∑ k, rectSquare (mask D t k)) = ∑ k ∈ keep t, rectSquare (D t k) := by
    rw [← show univ.filter (· ∈ keep t) = keep t by simp, Finset.sum_filter]
    exact sum_congr rfl fun k _ => by
      by_cases h : k ∈ keep t <;> simp [mask, h, rectSquare]
  have he (t : T) (k : K) :
      mask G t k + mask (fun t k => F t k - G t k) t k = mask F t k := by
    by_cases h : k ∈ keep t <;> simp [mask, h]
  have h := rectSquare_weighted_triangle p hp (mask G) (mask (fun t k => F t k - G t k))
  simpa only [he, hm] using h

/-- Norm arithmetic at the end of (M3). The squared ideal pair mass is
controlled by the conditional collision bound, before taking square roots. -/
theorem dilation_contraction_arithmetic (d d' i₁ i₂ r : ℝ) (hd : 0 ≤ d)
    (hi : 0 ≤ i₁) (hr : 0 ≤ r)
    (hone : √i₁ ≤ √d + 2 * √2 * r) (hcollision : i₂ ≤ i₁ / 2)
    (hpair : √d' ≤ √i₂ + 8 * √2 * r) :
    √d' ≤ √(d / 2) + 14 * r := by
  have htwo : 0 < (√2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcoef : 8 * (√2 : ℝ) + 2 ≤ 14 := by nlinarith
  have hu : √i₂ ≤ √d / √2 + 2 * r := by
    calc
      √i₂ ≤ √(i₁ / 2) := Real.sqrt_le_sqrt hcollision
      _ = √i₁ / √2 := Real.sqrt_div hi 2
      _ ≤ (√d + 2 * √2 * r) / √2 := div_le_div_of_nonneg_right hone htwo.le
      _ = _ := by field_simp
  rw [Real.sqrt_div hd]
  calc
    √d' ≤ √i₂ + 8 * √2 * r := hpair
    _ ≤ √d / √2 + 2 * r + 8 * √2 * r := add_le_add_left hu _
    _ = √d / √2 + (8 * √2 + 2) * r := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcoef hr) _

end Papers.LowTotalDegree.RevisedTensor
