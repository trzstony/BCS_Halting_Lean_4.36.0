module

public import Papers.LowTotalDegree.BCSHalting.TraceVectorFourier
import Mathlib.Tactic

/-! Fourier estimate for the local BLR test before puncturing the origin. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedFourier

open TraceCharacter Finset

variable {F I : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [Fintype I]

open Classical in
noncomputable def mean (f : (I → F) → ℝ) : ℝ :=
  (Fintype.card (I → F) : ℝ)⁻¹ * ∑ x, f x

open Classical in
theorem cubic (f : (I → F) → ℝ) :
    mean (fun y => f y * mean (fun x => f x * f (x + y))) = ∑ a, coeff f a ^ 3 := by
  have h (y : I → F) : mean (fun x => f x * f (x + y)) =
      ∑ a, vectorSign a y * (coeff f a * coeff f a) := by
    simpa only [mean, smul_eq_mul] using shifted_pair f f y
  let t : ℝ := (Fintype.card (I → F) : ℝ)⁻¹
  change t * (∑ y, f y * mean (fun x => f x * f (x + y))) = _
  calc
    _ = t * ∑ y, ∑ a, f y * (vectorSign a y * (coeff f a * coeff f a)) := by
      congr 1
      exact sum_congr rfl (fun y _ => by rw [h, mul_sum])
    _ = t * ∑ a, ∑ y, f y * (vectorSign a y * (coeff f a * coeff f a)) := by
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      have hc : coeff f a = mean (fun y => vectorSign a y * f y) := by
        simp only [coeff, mean, smul_eq_mul]
      have he (y : I → F) :
          f y * (vectorSign a y * (coeff f a * coeff f a)) =
            (vectorSign a y * f y) * (coeff f a * coeff f a) := by ring
      simp only [he, ← sum_mul]
      rw [← mul_assoc]
      change mean (fun y => vectorSign a y * f y) * (coeff f a * coeff f a) = _
      rw [← hc]
      ring

open Classical in
theorem parseval_sign (f : (I → F) → ℝ) (hf : ∀ x, f x * f x = 1) :
    ∑ a, coeff f a ^ 2 = 1 := by
  have hc : (Fintype.card (I → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa only [pow_two, hf, smul_eq_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hc] using ordered_parseval f f

open Classical in
/-- Some character correlates at least as strongly as the triple test. -/
theorem exists_coeff_ge_acceptance (f : (I → F) → ℝ) (hf : ∀ x, f x * f x = 1) :
    ∃ a, mean (fun y => f y * mean (fun x => f x * f (x + y))) ≤ coeff f a := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (coeff f) univ_nonempty
  refine ⟨a, ?_⟩
  rw [cubic]
  calc
    _ ≤ ∑ b, coeff f a * coeff f b ^ 2 :=
      sum_le_sum (fun b hb => by
        rw [pow_succ', pow_two]
        exact mul_le_mul_of_nonneg_right (ha b hb) (mul_self_nonneg _))
    _ = _ := by rw [← mul_sum, parseval_sign f hf, mul_one]


open Classical in
omit [Algebra (ZMod 2) F] in
theorem mean_one : mean (fun _ : I → F => (1 : ℝ)) = 1 := by
  simp [mean]

open Classical in
omit [Algebra (ZMod 2) F] in
theorem mean_one_sub_twice (g : (I → F) → ℝ) :
    mean (fun x => 1 - 2 * g x) = 1 - 2 * mean g := by
  simp only [mean, sum_sub_distrib, ← mul_sum, mul_sub]
  rw [← mul_left_comm (2 : ℝ)]
  have h := mean_one (F := F) (I := I)
  unfold mean at h
  linarith only [h]

theorem bitSign_mul_eq_agreement (a b : ZMod 2) :
    bitSign a * bitSign b = 1 - 2 * (if a = b then 0 else 1) := by
  have h (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [bitSign, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide]

open Classical in
/-- For a Boolean table, some trace-linear function has Hamming error at
most the full-space BLR rejection probability. -/
theorem full_space_classical (f : (I → F) → ZMod 2) :
    ∃ a : I → F,
      mean (fun x => if Algebra.trace (ZMod 2) F (a ⬝ᵥ x) = f x then 0 else 1)
        ≤ mean (fun y => mean (fun x => if f x + f y = f (x + y) then 0 else 1)) := by
  let g (x : I → F) := bitSign (f x)
  have hunit (x : I → F) : g x * g x = 1 := by
    unfold g bitSign
    split <;> norm_num
  obtain ⟨a, ha⟩ := exists_coeff_ge_acceptance g hunit
  refine ⟨a, ?_⟩
  have hc : coeff g a =
      1 - 2 * mean (fun x => if Algebra.trace (ZMod 2) F (a ⬝ᵥ x) = f x then 0 else 1) := by
    change mean (fun x => vectorSign a x * g x) = _
    simp_rw [vectorSign_dotProduct, g, bitSign_mul_eq_agreement]
    exact mean_one_sub_twice _
  have hswap (y : I → F) :
      g y * mean (fun x => g x * g (x + y)) =
        mean (fun x => g x * g y * g (x + y)) := by
    unfold mean
    rw [mul_left_comm (g y), mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have hrow (y : I → F) :
      mean (fun x => g x * g y * g (x + y)) =
        1 - 2 * mean (fun x => if f x + f y = f (x + y) then 0 else 1) := by
    simp_rw [g, ← bitSign_add (f _) (f y), bitSign_mul_eq_agreement]
    exact mean_one_sub_twice _
  simp_rw [hc, hswap, hrow] at ha
  rw [mean_one_sub_twice] at ha
  linarith


omit [Fintype F] [Fintype I] in
theorem mask_add_self (x : I → F) : x + x = 0 := by
  have h := congrArg (algebraMap (ZMod 2) F) (show (1 : ZMod 2) + 1 = 0 by decide)
  simp only [map_add, map_one, map_zero] at h
  funext i
  change x i + x i = 0
  calc
    _ = (1 + 1) * x i := by rw [add_mul, one_mul]
    _ = 0 := by rw [h, zero_mul]

open Classical in
/-- Filtering the raw independent pair law to distinct nonzero indices
loses no rejected samples when the origin is assigned zero. -/
theorem degenerate_pairs_pass (f : (I → F) → ZMod 2) (hf : f 0 = 0) :
    mean (fun y => mean (fun x => if f x + f y = f (x + y) then 0 else 1)) =
      mean (fun y => mean (fun x =>
        if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ f x + f y ≠ f (x + y) then 1 else 0)) := by
  congr 1
  funext y
  congr 1
  funext x
  by_cases hx : x = 0
  · subst x
    simp [hf]
  by_cases hy : y = 0
  · subst y
    simp [hf]
  by_cases hxy : x = y
  · subst y
    simp [hf, mask_add_self, show ∀ z : ZMod 2, z + z = 0 by decide]
  · by_cases h : f x + f y = f (x + y) <;> simp [hx, hy, hxy, h]


open Classical in
noncomputable def nonzeroMasks : Finset (I → F) := univ.erase 0

open Classical in
omit [Algebra (ZMod 2) F] in
theorem card_nonzeroMasks :
    (nonzeroMasks (F := F) (I := I)).card = Fintype.card (I → F) - 1 := by
  simp [nonzeroMasks, card_erase_of_mem]

local notation "NZ" => (nonzeroMasks (F := F) (I := I))

open Classical in
/-- Exact conditioning factor from the full mask space to punctured BLR. -/
theorem exists_punctured_approximation (f : (I → F) → ZMod 2) (hf : f 0 = 0)
    (hn : 2 < Fintype.card (I → F)) :
    ∃ a : I → F,
      (∑ x ∈ NZ, if Algebra.trace (ZMod 2) F (a ⬝ᵥ x) = f x then 0 else 1) /
        ((NZ).card : ℝ) ≤
      ((Fintype.card (I → F) : ℝ) - 2) / (Fintype.card (I → F) : ℝ) *
        ((∑ xy ∈ (NZ).offDiag,
          if f xy.1 + f xy.2 = f (xy.1 + xy.2) then 0 else 1) /
          ((NZ).offDiag.card : ℝ)) := by
  obtain ⟨a, ha⟩ := full_space_classical f
  refine ⟨a, ?_⟩
  let N : ℝ := Fintype.card (I → F)
  let loss (x : I → F) : ℝ := if Algebra.trace (ZMod 2) F (a ⬝ᵥ x) = f x then 0 else 1
  let reject (xy : (I → F) × (I → F)) : ℝ :=
    if f xy.1 + f xy.2 = f (xy.1 + xy.2) then 0 else 1
  have hl : (∑ x, loss x) = ∑ x ∈ NZ, loss x := by
    rw [← sum_erase_add univ loss (mem_univ 0), show loss 0 = 0 by simp [loss, hf],
      add_zero]
    rfl
  have hs : (∑ xy ∈ (NZ).offDiag, reject xy) =
      ∑ xy, reject xy := by
    apply sum_subset (subset_univ _)
    intro xy _ hnxy
    have h : ¬(xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 ≠ xy.2) := by
      simpa [nonzeroMasks, mem_offDiag] using hnxy
    rcases not_and_or.mp h with h | h
    · simp [reject, not_ne_iff.mp h, hf]
    rcases not_and_or.mp h with h | h
    · simp [reject, not_ne_iff.mp h, hf]
    · simp [reject, not_ne_iff.mp h, hf, mask_add_self,
        show ∀ z : ZMod 2, z + z = 0 by decide]
  have ht : mean (fun y => mean (fun x => reject (x, y))) =
      N⁻¹ * N⁻¹ * ∑ xy ∈ (NZ).offDiag, reject xy := by
    change N⁻¹ * (∑ y, N⁻¹ * ∑ x, reject (x, y)) = _
    rw [hs, Fintype.sum_prod_type_right, ← mul_sum, mul_assoc]
  have hN : 2 < N := by dsimp only [N]; exact_mod_cast hn
  have hm : ((NZ).card : ℝ) = N - 1 := by
    rw [card_nonzeroMasks, Nat.cast_sub (by omega), Nat.cast_one]
  have hnz : 2 ≤ (NZ).card := by
    rw [card_nonzeroMasks]
    omega
  have hd : ((NZ).offDiag.card : ℝ) = (N-1)*(N-2) := by
    rw [offDiag_card, Nat.cast_sub (by nlinarith), Nat.cast_mul, hm]
    ring
  change N⁻¹ * (∑ x, loss x) ≤ mean (fun y => mean (fun x => reject (x, y))) at ha
  rw [ht, hl] at ha
  change (∑ x ∈ NZ, loss x) / ((NZ).card : ℝ) ≤
    (N-2)/N * ((∑ xy ∈ (NZ).offDiag, reject xy) / ((NZ).offDiag.card : ℝ))
  rw [hm, hd]
  have hh := mul_le_mul_of_nonneg_left ha
    (div_nonneg (show 0 ≤ N by linarith) (show 0 ≤ N-1 by linarith))
  have hn₀ : N ≠ 0 := by linarith
  have hn₁ : N - 1 ≠ 0 := by linarith
  have hn₂ : N - 2 ≠ 0 := by linarith
  convert hh using 1 <;> field_simp

end Papers.LowTotalDegree.BCSHalting.RecoveryPuncturedFourier
