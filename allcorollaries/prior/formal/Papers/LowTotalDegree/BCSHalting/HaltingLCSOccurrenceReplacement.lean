module

public import Papers.LowTotalDegree.BCSHalting.BaseRestrictionGap
public import Papers.LowTotalDegree.BCSHalting.CVYFullRelatorAveraging
import Mathlib.Tactic

/-! Mean defect transfer for the actual bounded signed test words.
The weight tracks repeated and inverse occurrences, not just support.
-/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.HaltingLCSOccurrenceReplacement

open Matrix SlofstraSixRows BaseRestrictionGap CVYFullRelatorAveraging
open CVYFullCornerWord
open scoped BigOperators Matrix.Norms.Frobenius

variable {n S R : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] [Fintype R]

theorem distance_inv (A B : U n) : hsDistance A⁻¹ B⁻¹ = hsDistance A B := by
  calc
    _ = hsDistance (A⁻¹ * B) (B⁻¹ * B) := (hsDistance_right B A⁻¹ B⁻¹).symm
    _ = hsDistance (A * (A⁻¹ * B)) (A * (B⁻¹ * B)) :=
      (hsDistance_left A _ _).symm
    _ = _ := by rw [← mul_assoc A A⁻¹ B, mul_inv_cancel, one_mul, inv_mul_cancel, mul_one,
      hsDistance_symm B A]

omit [Fintype S] [DecidableEq S] in
theorem signed_distance (U₀ V₀ : S → U n) (s : S × Bool) :
    hsDistance (signedUnitary U₀ s) (signedUnitary V₀ s) = hsDistance (U₀ s.1) (V₀ s.1) := by
  rcases s with ⟨a,b⟩
  cases b
  · simp [signedUnitary]
  · simpa only [signedUnitary, ite_true] using distance_inv (U₀ a) (V₀ a)

omit [Fintype S] [DecidableEq S] in
theorem word_distance (U₀ V₀ : S → U n) (r : List (S × Bool)) :
    hsDistance (r.map (signedUnitary U₀)).prod (r.map (signedUnitary V₀)).prod ≤
      (r.map fun a => hsDistance (U₀ a.1) (V₀ a.1)).sum := by
  induction r with
  | nil => simp [hsDistance]
  | cons a r ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hs_mul_le _ _ _ _).trans (by rw [signed_distance]; exact add_le_add le_rfl ih)

omit [Fintype S] [DecidableEq S] in
theorem word_distance_sq (U₀ V₀ : S → U n) (r : List (S × Bool)) :
    hsDistance (r.map (signedUnitary U₀)).prod (r.map (signedUnitary V₀)).prod ^ 2 ≤
      (r.length : ℝ) * (r.map fun a => hsDistance (U₀ a.1) (V₀ a.1) ^ 2).sum := by
  let d (a : S × Bool) := hsDistance (U₀ a.1) (V₀ a.1)
  have h := word_distance U₀ V₀ r
  have hnon : 0 ≤ hsDistance (r.map (signedUnitary U₀)).prod
      (r.map (signedUnitary V₀)).prod := by unfold hsDistance; positivity
  have hsq := (sq_le_sq₀ hnon (hnon.trans h)).2 h
  refine hsq.trans ?_
  simpa only [Multiset.sum_coe, Multiset.coe_card, Multiset.map_coe, List.length_map,
    List.map_map, Function.comp_def, d] using
    Multiset.sq_sum_le_card_mul_sum_sq ((r.map d : List ℝ) : Multiset ℝ)

/-- If every original occurrence is dominated by its allocation of
replacement weight, the new word defects stay small in the same norm. -/
theorem mean_replacement (U₀ V₀ : S → U n) (words : R → List (S × Bool))
    (ν : R → ℝ) (μ : S → ℝ) (hν : ∀ r, 0 ≤ ν r) (L : ℕ)
    (hL : ∀ r, (words r).length ≤ L)
    (hDom : ∀ s, (∑ r, ν r * (occurrences s (words r) : ℝ)) ≤ 2 * (L : ℝ) * μ s) :
    (∑ r, ν r * hsDistance ((words r).map (signedUnitary V₀)).prod 1 ^ 2) ≤
      2 * (∑ r, ν r * hsDistance ((words r).map (signedUnitary U₀)).prod 1 ^ 2) +
      4 * (L : ℝ) ^ 2 * ∑ s, μ s * hsDistance (U₀ s) (V₀ s) ^ 2 := by
  let δ (s : S) := hsDistance (U₀ s) (V₀ s) ^ 2
  let old (r : R) := hsDistance ((words r).map (signedUnitary U₀)).prod 1 ^ 2
  let new (r : R) := hsDistance ((words r).map (signedUnitary V₀)).prod 1 ^ 2
  let load (r : R) := ((words r).map fun a => δ a.1).sum
  have wh (r : R) : new r ≤ 2 * old r + 2 * L * load r := by
    let A := ((words r).map (signedUnitary U₀)).prod
    let B := ((words r).map (signedUnitary V₀)).prod
    have htri := hsDistance_triangle B A 1
    rw [hsDistance_symm B A, add_comm] at htri
    have hn : 0 ≤ hsDistance B 1 := by unfold hsDistance; positivity
    have hsq := (sq_le_sq₀ hn (hn.trans htri)).2 htri
    have hlen : ((words r).length : ℝ) ≤ L := by exact_mod_cast hL r
    have hload : 0 ≤ load r := List.sum_nonneg (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact sq_nonneg _)
    have hv : hsDistance A B ^ 2 ≤ L * load r :=
      (word_distance_sq U₀ V₀ (words r)).trans (mul_le_mul_of_nonneg_right hlen hload)
    change hsDistance B 1 ^ 2 ≤ 2 * hsDistance A 1 ^ 2 + 2 * L * load r
    nlinarith only [hsq, hv, sq_nonneg (hsDistance A 1 - hsDistance A B)]
  have hload := occurrence_average_le words μ ν L δ (fun _ => sq_nonneg _) hDom
  change (∑ r, ν r * new r) ≤ 2 * (∑ r, ν r * old r) + 4 * (L : ℝ)^2 * ∑ s, μ s * δ s
  calc
    _ ≤ ∑ r, ν r * (2 * old r + 2 * L * load r) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (wh r) (hν r)
    _ = 2 * (∑ r, ν r * old r) + (2 * L : ℝ) * ∑ r, ν r * load r := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ 2 * (∑ r, ν r * old r) + (2 * L : ℝ) * (2 * (L : ℝ) * ∑ s, μ s * δ s) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hload (by positivity))
    _ = _ := by ring

def occurrenceMass (words : R → List (S × Bool)) (ν : R → ℝ) (s : S) : ℝ :=
  ∑ r, ν r * (occurrences s (words r) : ℝ)

/-- Use this on the subword of occurrences at one matrix-entry pair.
The denominator is its total expected occurrence count, bounded by L. -/
theorem occurrence_total_le (words : R → List (S × Bool)) (ν : R → ℝ)
    (hν : ∀ r, 0 ≤ ν r) (hn : ∑ r, ν r = 1) (L : ℕ)
    (hLen : ∀ r, (words r).length ≤ L) :
    (∑ s, occurrenceMass words ν s) ≤ L := by
  unfold occurrenceMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hsum (r : R) : (∑ s, (occurrences s (words r) : ℝ)) = (words r).length := by
    have h := occurrence_expansion (words r) (fun _ => 1)
    simpa [List.map_const, List.sum_replicate] using h.symm
  simp_rw [hsum]
  calc
    _ ≤ ∑ r, ν r * (L : ℝ) := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hLen r) (hν r)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

def mixedOccurrenceLaw (c : S → ℝ) (s : S) : ℝ :=
  (c s / (∑ t, c t) + 1 / (Fintype.card S : ℝ)) / 2

omit [DecidableEq S] in
theorem occurrence_mixture_sum [Nonempty S] (c : S → ℝ) (h : 0 < ∑ s, c s) :
    ∑ s, mixedOccurrenceLaw c s = 1 := by
  simp only [mixedOccurrenceLaw]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, div_self h.ne']
  norm_num [div_eq_mul_inv, nsmul_eq_mul, Fintype.card_ne_zero]

omit [DecidableEq S] in
/-- The first half of the mixture dominates the complete occurrence
law, and the other half controls every adjoined label individually. -/
theorem occurrence_mixture_bounds [Nonempty S] (c : S → ℝ) (hc : ∀ s, 0 ≤ c s)
    (h : 0 < ∑ s, c s) (L : ℝ) (hL : (∑ s, c s) ≤ L) (s : S) :
    c s ≤ 2 * L * mixedOccurrenceLaw c s ∧
      1 / (2 * (Fintype.card S : ℝ)) ≤ mixedOccurrenceLaw c s := by
  have hC : 0 ≤ (1 : ℝ) / Fintype.card S := by positivity
  have hD : 0 ≤ c s / (∑ t, c t) := div_nonneg (hc s) h.le
  have hcs := mul_le_mul_of_nonneg_left hL hD
  have he : (c s / (∑ t, c t)) * (∑ t, c t) = c s := div_mul_cancel₀ _ h.ne'
  rw [he] at hcs
  unfold mixedOccurrenceLaw
  constructor
  · nlinarith only [hcs, mul_nonneg hC (h.le.trans hL)]
  · rw [mul_comm 2, ← div_div]
    linarith only [hD]


end Papers.LowTotalDegree.BCSHalting.HaltingLCSOccurrenceReplacement
