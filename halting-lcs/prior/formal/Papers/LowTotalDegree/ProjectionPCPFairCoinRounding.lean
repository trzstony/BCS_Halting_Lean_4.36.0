module

public import Papers.LowTotalDegree.BCSHalting.RepetitionProof.Part03
import Mathlib.Tactic

/-! Round rational question weights on their existing support to a dyadic
distribution by rounding up just enough entries. This section compares the
actual weighted rejection scores before and after rounding. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFairCoinRounding

open Finset QuantumParallelRepetition QuantumParallelRepetition.Pinsker
open QuantumParallelRepetition.ClassicalInformation
open scoped BigOperators

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Retain only existing support and add one unit to exactly the residual
number of entries after flooring. -/
theorem exists_rounded (p : E → ℝ) (hP : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (b : ℕ) :
    ∃ (up : Finset E) (n : E → ℕ),
      (∀ i ∈ up, 0 < p i) ∧
      (∀ i, n i = distributionFloorNumerator (2 ^ b) p i + if i ∈ up then 1 else 0) ∧
      (∑ i, n i) = 2 ^ b ∧
      (∀ i, p i = 0 → n i = 0) ∧
      finiteTotalVariation p (fun i => (n i : ℝ) / ((2 ^ b : ℕ) : ℝ)) ≤
        (Fintype.card E : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
  let d : ℕ := 2 ^ b
  let c : E → ℕ := distributionFloorNumerator d p
  let r := d - ∑ i, c i
  let S := univ.filter (fun i => 0 < p i)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : 0 < (d : ℝ) := by exact_mod_cast hd
  have hInv : 0 ≤ 1 / (d : ℝ) := by positivity
  have hc : (∑ i, c i) ≤ d := distributionFloorNumerator_sum_le d p hP hp
  have hDefect (i : E) : 0 ≤ p i - (c i : ℝ) / d :=
    sub_nonneg.mpr (distributionFloorProbability_le d hd p hP i)
  have hUnit (i : E) : p i - (c i : ℝ) / d < 1 / (d : ℝ) :=
    distributionFloorProbability_error_lt d hd p i
  have hcZ (i : E) (hi : p i = 0) : c i = 0 := by
    simp [c, distributionFloorNumerator, hi]
  have hRes : (r : ℝ) / d = ∑ i, (p i - (c i : ℝ) / d) :=
    distributionFloorResidual_probability_eq_sum d hd p hP hp
  have hr : r ≤ S.card := by
    have hsum : (r : ℝ) / d ≤ (S.card : ℝ) / d := by
      have hRestrict : (∑ i ∈ S, (p i - (c i : ℝ) / d)) = ∑ i, (p i - (c i : ℝ) / d) := by
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have hZ : p i = 0 :=
          le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))) (hP i)
        simp [hZ, hcZ i hZ]
      rw [hRes, ← hRestrict]
      simpa only [sum_const, nsmul_eq_mul, mul_one_div] using
        (sum_le_sum fun i (_ : i ∈ S) => (hUnit i).le)
    exact_mod_cast (div_le_div_iff_of_pos_right hdc).mp hsum
  obtain ⟨up, hu, huCard⟩ := exists_subset_card_eq hr
  let n (i : E) := c i + if i ∈ up then 1 else 0
  have huP (i : E) (hi : i ∈ up) : 0 < p i :=
    (mem_filter.mp (hu hi)).2
  have hUpSum : (∑ i : E, if i ∈ up then 1 else 0 : ℕ) = up.card := by simp
  have hN : (∑ i, n i) = d := by
    simp only [n, sum_add_distrib, hUpSum, huCard, r]
    omega
  refine ⟨up, n, huP, fun _ => rfl, hN, ?_, ?_⟩
  · intro i hi
    have hni : i ∉ up := fun hu => (huP i hu).ne' hi
    simp [n, hcZ i hi, hni]
  · have hDist (i : E) : |p i - (n i : ℝ) / d| ≤ 1 / (d : ℝ) := by
      by_cases hi : i ∈ up
      · simp only [n, hi, ite_true, Nat.cast_add, Nat.cast_one, add_div, sub_add_eq_sub_sub]
        exact abs_le.mpr ⟨by linarith only [hDefect i], by linarith only [hUnit i, hInv]⟩
      · have hni : n i = c i := by simp [n, hi]
        rw [hni, abs_of_nonneg (hDefect i)]
        exact (hUnit i).le
    have hsum := sum_le_sum (fun i (_ : i ∈ univ) => hDist i)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one_div] at hsum
    have hBound : 0 ≤ (Fintype.card E : ℝ) / d := by positivity
    change (∑ i, |p i - (n i : ℝ) / d|) / 2 ≤ (Fintype.card E : ℝ) / d
    linarith only [hsum, hBound]

omit [DecidableEq E] in
/-- Two errors are preserved simultaneously: exact zero on the support and
at least half the rejection gap for every bounded rejection score. -/
theorem exists_half_gap (p : E → ℝ) (hP : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    {c : ℝ} (hc : 0 < c) (b : ℕ)
    (hb : 2 * (Fintype.card E : ℝ) / c < ((2 ^ b : ℕ) : ℝ)) :
    ∃ n : E → ℕ, (∑ i, n i) = 2 ^ b ∧
      (∀ g : E → ℝ, (∀ i, 0 < p i → g i = 0) →
        ∑ i, ((n i : ℝ) / ((2 ^ b : ℕ) : ℝ)) * g i = 0) ∧
      (∀ f : E → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → c ≤ ∑ i, p i * f i →
        c / 2 ≤ ∑ i, ((n i : ℝ) / ((2 ^ b : ℕ) : ℝ)) * f i) := by
  classical
  obtain ⟨_, n, _, _, hn, hSupp, hTV⟩ := exists_rounded p hP hp b
  let D : ℝ := ((2 ^ b : ℕ) : ℝ)
  let q (i : E) : ℝ := (n i : ℝ) / D
  have hD : 0 < D := by norm_num [D]
  have hq : ∑ i, q i = 1 := by simp only [q, ← sum_div, ← Nat.cast_sum, hn, D, div_self hD.ne']
  have hSmall : (Fintype.card E : ℝ) / D < c / 2 := by
    have h := (div_lt_iff₀ hc).mp hb
    apply (div_lt_iff₀ hD).mpr
    nlinarith only [h]
  refine ⟨n, hn, ?_, ?_⟩
  · intro g hg
    apply sum_eq_zero
    intro i _
    by_cases hi : 0 < p i
    · simp [hg i hi]
    · simp [hSupp i (le_antisymm (le_of_not_gt hi) (hP i))]
  · intro f hf hf1 hLower
    have h := winning_expectation_transfer q p f hq hp hf hf1
    rw [finiteTotalVariation_comm] at h
    linarith only [h, hLower, hSmall, hTV]

omit [DecidableEq E] in
/-- A uniform draw of a string of exactly (b) fair bits realizes the dyadic
weight vector, including zero entries, with no approximation. -/
theorem exists_fair_bits_law {b : ℕ} (n : E → ℕ) (hn : ∑ i, n i = 2 ^ b) :
    ∃ sample : (Fin b → Bool) → E, ∀ f : E → ℝ,
      (𝔼 t : Fin b → Bool, f (sample t)) =
        ∑ i, ((n i : ℝ) / ((2 ^ b : ℕ) : ℝ)) * f i := by
  classical
  have hCard : Fintype.card (Fin b → Bool) = Fintype.card (Σ i : E, Fin (n i)) := by
    simp [Fintype.card_sigma, hn]
  let e := Fintype.equivOfCardEq hCard
  refine ⟨fun t => (e t).1, fun f => ?_⟩
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Equiv.sum_comp e (fun a : Σ i : E, Fin (n i) => f a.1), Fintype.sum_sigma, sum_div]
  apply sum_congr rfl
  intro i _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [DecidableEq E] in
theorem exists_fair_bits_half_gap (p : E → ℝ) (hP : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    {c : ℝ} (hc : 0 < c) (b : ℕ)
    (hb : 2 * (Fintype.card E : ℝ) / c < ((2 ^ b : ℕ) : ℝ)) :
    ∃ sample : (Fin b → Bool) → E,
      (∀ g : E → ℝ, (∀ i, 0 < p i → g i = 0) → (𝔼 t, g (sample t)) = 0) ∧
      (∀ f : E → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) → c ≤ ∑ i, p i * f i →
        c / 2 ≤ 𝔼 t, f (sample t)) := by
  obtain ⟨n, hn, hZero, hGap⟩ := exists_half_gap p hP hp hc b hb
  obtain ⟨sample, hLaw⟩ := exists_fair_bits_law n hn
  refine ⟨sample, ?_, ?_⟩
  · intro g h
    rw [hLaw]
    exact hZero g h
  · intro f h h' hl
    rw [hLaw]
    exact hGap f h h' hl

end Papers.LowTotalDegree.ProjectionPCPFairCoinRounding
