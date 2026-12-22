module

public import Papers.LowTotalDegree.RevisedTensor.ProductLaw
public import Papers.LowTotalDegree.Sampling
import Mathlib.Tactic

/-! The Section 2 common-block coupling from the uniform distinct-pair law. -/

@[expose] public section
namespace Papers.LowTotalDegree.RevisedTensor

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

noncomputable def pointMarginal (μ : Finset Q → ℝ) (s : Finset Q) (x : Q) : ℝ :=
  μ s * ((if x ∈ s then (1 : ℝ) else 0) / s.card)

noncomputable def pairJoint (μ : Finset Q → ℝ) (s : Finset Q) (z x : Q) : ℝ :=
  pointMarginal μ s z * condZ (Fintype.card Q) s z x

theorem pairJoint_symmetric (μ : Finset Q → ℝ) (s : Finset Q) (z x : Q) :
    pairJoint μ s z x = pairJoint μ s x z := by
  by_cases h : x = z
  · subst x; rfl
  · simp only [pairJoint, pointMarginal, condZ, h, Ne.symm h, ite_false, zero_div, zero_add,
      ne_eq, not_false_eq_true, and_true]
    by_cases hz : z ∈ s <;> by_cases hx : x ∈ s <;> simp [hz, hx]

noncomputable def fromDistinctPairs {μ : Finset Q → ℝ} (h : IsPairLaw μ) :
    CommonBlockLaw (Finset Q) Q := by
  have hn : 0 < Fintype.card Q := by have := h.two_le_card; omega
  have hm (s : Finset Q) (x : Q) : 0 ≤ pointMarginal μ s x := by
    exact mul_nonneg (h.nonneg s) (div_nonneg (ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _))
  have hj (s : Finset Q) (z x : Q) : 0 ≤ pairJoint μ s z x := by
    by_cases hm0 : μ s = 0
    · simp [pairJoint, pointMarginal, hm0]
    have hcard := card_sub_one_pos_of_two_le (h.two_le_of_ne_zero s hm0)
    have hn' : (0 : ℝ) < Fintype.card Q := by exact_mod_cast hn
    have hh : (0 : ℝ) ≤ 1 - 1 / Fintype.card Q :=
      sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hn))
    exact mul_nonneg (hm s z) (add_nonneg
      (div_nonneg (ite_nonneg zero_le_one le_rfl) hn'.le)
      (mul_nonneg hh (div_nonneg (ite_nonneg zero_le_one le_rfl) hcard.le)))
  have hsum (s : Finset Q) (x : Q) : ∑ z, pairJoint μ s z x = pointMarginal μ s x := by
    by_cases hμ : μ s = 0
    · simp [pairJoint, pointMarginal, hμ]
    by_cases hx : x ∈ s
    · have hh := sum_condZ_eq hn (h.two_le_of_ne_zero s hμ) hx
      simp only [pairJoint, pointMarginal, mul_assoc, ← Finset.mul_sum, hx, ite_true]
      congr 1
      have he : univ.filter (fun z => z ∈ s) = s := by ext; simp
      calc
        _ = ∑ z ∈ univ.filter (fun z => z ∈ s),
            (1 / (s.card : ℝ)) * condZ (Fintype.card Q) s z x := by
          rw [Finset.sum_filter]
          exact sum_congr rfl fun z _ => by by_cases hz : z ∈ s <;> simp [hz]
        _ = ∑ z ∈ s, (1 / (s.card : ℝ)) * condZ (Fintype.card Q) s z x :=
          sum_congr he fun _ _ => rfl
        _ = _ := hh
    · have hz (z : Q) : pairJoint μ s z x = 0 := by
        by_cases hz' : z ∈ s
        · have hne : x ≠ z := fun he => hx (he.symm ▸ hz')
          simp [pairJoint, condZ, hx, hne]
        · simp [pairJoint, pointMarginal, hz']
      simp [hz, pointMarginal, hx]
  refine ⟨fun _ => 1 / Fintype.card Q, fun _ => by positivity, ?_, pairJoint μ, hj,
    pointMarginal μ, hm, h.marginal_eq, ?_, hsum, ?_⟩
  · have hn' : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hn']
  · intro s z
    simpa only [pairJoint_symmetric μ s z] using hsum s z
  · intro z x
    have hh := h.sampleProb_eq z x
    change sampleProb μ z x = _
    rw [hh]
    ring

variable {G A : Type*}

open scoped Classical in
/-- The abstract collision hypothesis follows from the local agreement cap. -/
theorem fromDistinctPairs_collision {μ : Finset Q → ℝ} (h : IsPairLaw μ)
    (f : Finset Q → Q → G → A)
    (hlocal : ∀ s, μ s ≠ 0 → ∀ z ∈ s, ∀ g k, f s z g ≠ f s z k →
      ((s.filter fun x => f s x g = f s x k).card : ℝ) ≤ ((s.card : ℝ) - 1) / 2) :
    (fromDistinctPairs h).HasCollision f := by
  intro s z g k hne
  rw [(fromDistinctPairs h).marginal_last]
  change (∑ x, if f s x g = f s x k then pairJoint μ s z x else 0) ≤ pointMarginal μ s z / 2
  by_cases hm0 : μ s = 0
  · simp [pairJoint, pointMarginal, hm0]
  by_cases hz : z ∈ s
  · have hn : 0 < Fintype.card Q := by have := h.two_le_card; omega
    have hh := agreement_prob_le hn (h.two_le_of_ne_zero s hm0)
      (g := fun x => f s x g) (h := fun x => f s x k) (x := z) hne
      (χ := 1 / 2)
      (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hlocal s hm0 z hz g k hne)
    have hcond : (1 - 1 / (Fintype.card Q : ℝ)) * (1 / 2) ≤ 1 / 2 := by
      linarith [show (0 : ℝ) ≤ 1 / Fintype.card Q by positivity]
    have hpm : 0 ≤ pointMarginal μ s z := (fromDistinctPairs h).marginal_nonneg s z
    have hd := mul_le_mul_of_nonneg_left (hh.trans hcond) hpm
    simp only [mul_ite, mul_one, mul_zero, Finset.mul_sum] at hd
    simpa only [pairJoint, div_eq_mul_inv, one_mul] using hd
  · simp [pairJoint, pointMarginal, hz]

end Papers.LowTotalDegree.RevisedTensor
