module

public import Papers.LowTotalDegree.BCSHalting.ALTPeelAggregate
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The Cheeger inequality on the eigenvalue list of an actual unitary
tuple. The finite layer-cake and per-unitary Schmidt commutator estimate
are reused, so the proof uses no integration or graph approximation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTDiagonalCheeger

open Matrix Round ALTNormalizedCoarea ALTMatrixCoarea ALTHermitianCoarea
open BaseSpectralLayer BaseSpectralCutEstimate BaseSchmidtMismatch ALTSpectralRankTrace
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k] [Nonempty k]
local notation "M" => Matrix d d ℂ

def CutExpansion (U : k → unitary M) (c : ℝ) : Prop :=
  ∀ S : Finset d, 2 * S.card ≤ Fintype.card d →
    4 * (Fintype.card k : ℝ) * c * S.card ≤ energy U (BaseSpectralCutEstimate.cut S)

theorem law_pos_subset {f : d → ℝ} (T : Law (fun i => f i ^ 2))
    (hf : ∀ i, 0 ≤ f i) (S : Finset d) (hS : 0 < T.mass S) :
    S ⊆ positives f := by
  intro i hi
  have h := Finset.single_le_sum (s := Finset.univ) (a := S)
    (f := fun X => T.mass X * bit X i)
    (fun X _ => mul_nonneg (T.nonneg X) (bit_nonneg X i)) (Finset.mem_univ S)
  rw [T.marginal, bit, ite_eq_left hi, mul_one] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    by_contra! hneg
    have hz : f i = 0 := le_antisymm hneg (hf i)
    rw [hz, zero_pow (by norm_num)] at h
    exact (not_le_of_gt hS) h⟩

omit [Nonempty k] in
theorem energy_real_smul (U : k → unitary M) (c : ℝ) (X : M) :
    energy U (c • X) = c ^ 2 * energy U X := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem nonnegative_diagonal_unit (U : k → unitary M) (c : ℝ) (hc : 0 ≤ c)
    (hCut : CutExpansion U c) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hHalf : 2 * (positives f).card ≤ Fintype.card d) (hOne : (∑ i, f i ^ 2) = 1) :
    4 * (Fintype.card k : ℝ) * c ^ 2 ≤ energy U (weight f) := by
  let K := (Fintype.card k : ℝ)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨T⟩ := exists_law (fun i => f i ^ 2) (fun _ => sq_nonneg _)
  let A (j : k) := ‖(U j : M) * weight f - weight f * (U j : M)‖
  have hLower (S : Finset d) :
      T.mass S * (4 * K * c * S.card) ≤ T.mass S * energy U (BaseSpectralCutEstimate.cut S) := by
    by_cases hz : T.mass S = 0
    · rw [hz, zero_mul, zero_mul]
    · have hp : 0 < T.mass S := lt_of_le_of_ne (T.nonneg S) (Ne.symm hz)
      have hCard :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card (law_pos_subset T hf S hp))).trans hHalf
      exact mul_le_mul_of_nonneg_left (hCut S hCard) (T.nonneg S)
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun S _ => hLower S
  have hLeft : (∑ S, T.mass S * (4 * K * c * (S.card : ℝ))) = 4 * K * c := by
    simp_rw [mul_left_comm (T.mass _)]
    rw [← Finset.mul_sum, T.sum_card, hOne, mul_one]
  rw [hLeft] at hSum
  have hAvg : (∑ S, T.mass S * energy U (BaseSpectralCutEstimate.cut S)) ≤ 2 * ∑ j, A j := by
    unfold energy
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => average_commutator_le (U j) f hf hOne T
  have hC := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset k) (fun _ => 1) A
  have hE : (∑ j, A j ^ 2) = energy U (weight f) := rfl
  have hCS : (∑ j, A j) ≤ √K * √(energy U (weight f)) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hE, K] using hC
  have hBound := hSum.trans (hAvg.trans (mul_le_mul_of_nonneg_left hCS (by norm_num)))
  have h2 : 2 * K * c ≤ √K * √(energy U (weight f)) := by linarith only [hBound]
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * K * c) h2 2
  have hEng : 0 ≤ energy U (weight f) := by unfold energy; positivity
  rw [mul_pow (√K), Real.sq_sqrt hK.le, Real.sq_sqrt hEng] at hSq
  apply (mul_le_mul_iff_of_pos_left hK).mp
  convert hSq using 1; ring

theorem nonnegative_diagonal_gap (U : k → unitary M) (c : ℝ) (hc : 0 ≤ c)
    (hCut : CutExpansion U c) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hHalf : 2 * (positives f).card ≤ Fintype.card d) :
    4 * (Fintype.card k : ℝ) * c ^ 2 * (∑ i, f i ^ 2) ≤ energy U (weight f) := by
  let N := ∑ i, f i ^ 2
  have hN : 0 ≤ N := by unfold N; positivity
  by_cases hzero : N = 0
  · change 4 * (Fintype.card k : ℝ) * c ^ 2 * N ≤ _
    rw [hzero, mul_zero]
    unfold energy
    positivity
  · let s := √N
    have hs : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne hN (Ne.symm hzero))
    have hs2 : s ^ 2 = N := Real.sq_sqrt hN
    let g (i : d) := s⁻¹ * f i
    have hg (i : d) : 0 ≤ g i := mul_nonneg (inv_nonneg.mpr hs.le) (hf i)
    have hOne : (∑ i, g i ^ 2) = 1 := by
      simp only [g, mul_pow, ← Finset.mul_sum, inv_pow, hs2]
      change N⁻¹ * N = 1
      exact inv_mul_cancel₀ hzero
    have hGP : positives g = positives f := by
      ext i
      simp only [positives, Finset.mem_filter, Finset.mem_univ, true_and, g,
        mul_pos_iff_of_pos_left (inv_pos.mpr hs)]
    have hGG := nonnegative_diagonal_unit U c hc hCut g hg (hGP.symm ▸ hHalf) hOne
    have hF : weight f = s • weight g := by
      rw [weight_smul]
      congr 1
      funext i
      change f i = s * (s⁻¹ * f i)
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hF, energy_real_smul, hs2]
    change 4 * (Fintype.card k : ℝ) * c ^ 2 * N ≤ _
    rw [mul_comm N]
    exact mul_le_mul_of_nonneg_right hGG hN

theorem filter_card_equiv {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b)
    (P : b → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun i => P (e i))).card := by
  conv_lhs => rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  rfl

omit [DecidableEq d] in
theorem exists_median (f : d → ℝ) [Nonempty d] :
    ∃ a : ℝ, 2 * (Finset.univ.filter fun i => f i < a).card ≤ Fintype.card d ∧
      2 * (Finset.univ.filter fun i => a < f i).card ≤ Fintype.card d := by
  let n := Fintype.card d
  have hn : 0 < n := Fintype.card_pos
  let e : Fin n ≃ d := Fintype.equivOfCardEq (by simp [n])
  let g (i : Fin n) := f (e i)
  let p := Tuple.sort g
  let E := p.trans e
  let z (i : Fin n) := f (E i)
  have hz : Monotone z := Tuple.monotone_sort g
  let j : Fin n := ⟨n / 2, by omega⟩
  let a := z j
  refine ⟨a, ?_, ?_⟩
  · rw [filter_card_equiv E (fun i => f i < a)]
    change 2 * (Finset.univ.filter fun i => z i < a).card ≤ n
    have h : (Finset.univ.filter fun i => z i < a).card ≤ j.val := by
      apply le_of_not_gt
      intro hh
      have he : z j < a := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hz).mp hh
      exact lt_irrefl a he
    have hj : j.val = n / 2 := rfl
    omega
  · rw [filter_card_equiv E (fun i => a < f i)]
    change 2 * (Finset.univ.filter fun i => a < z i).card ≤ n
    have hsub : (Finset.univ.filter fun i => a < z i) ⊆ Finset.Ioi j := by
      intro i hi
      rw [Finset.mem_Ioi]
      by_contra! hin
      exact (not_lt_of_ge (hz hin)) (Finset.mem_filter.mp hi).2
    have h := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at h
    have hj : j.val = n / 2 := rfl
    omega

def posAt (a : ℝ) (f : d → ℝ) (i : d) := max 0 (f i - a)

def negAt (a : ℝ) (f : d → ℝ) (i : d) := max 0 (a - f i)

theorem positive_negative_squares (a x : ℝ) :
    max 0 (x - a) ^ 2 + max 0 (a - x) ^ 2 = (x - a) ^ 2 := by
  rcases le_total a x with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), zero_pow (by norm_num),
      add_zero]
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_pow (by norm_num),
      zero_add]
    ring

theorem positive_negative_pair (a x y : ℝ) :
    (max 0 (x - a) - max 0 (y - a)) ^ 2 + (max 0 (a - x) - max 0 (a - y)) ^ 2 ≤
      (x - y) ^ 2 := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_right (sub_nonneg.mpr hy),
      max_eq_left (sub_nonpos.mpr hx), max_eq_left (sub_nonpos.mpr hy)]
    ring_nf
    exact le_rfl
  · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hy),
      max_eq_left (sub_nonpos.mpr hx), max_eq_right (sub_nonneg.mpr hy)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_right (sub_nonneg.mpr hy),
      max_eq_right (sub_nonneg.mpr hx), max_eq_left (sub_nonpos.mpr hy)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonpos.mpr hx), max_eq_left (sub_nonpos.mpr hy),
      max_eq_right (sub_nonneg.mpr hx), max_eq_right (sub_nonneg.mpr hy)]
    ring_nf
    exact le_rfl

def mean (f : d → ℝ) : ℝ := (∑ i, f i) / Fintype.card d

omit [DecidableEq d] in
theorem mean_minimizes_squared [Nonempty d] (f : d → ℝ) (a : ℝ) :
    (∑ i, (f i - mean f) ^ 2) ≤ ∑ i, (f i - a) ^ 2 := by
  let g (i : d) := f i - mean f
  let t := mean f - a
  have hd : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have hg : (∑ i, g i) = 0 := by
    unfold g mean
    rw [Finset.sum_sub_distrib]
    simp [hd, mul_div_cancel₀]
  have h (i : d) : (f i - a) ^ 2 = g i ^ 2 + 2 * t * g i + t ^ 2 := by
    unfold g t
    ring
  change (∑ i, g i ^ 2) ≤ _
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hg, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem diagonal_mean_gap [Nonempty d] (U : k → unitary M) (c : ℝ) (hc : 0 ≤ c)
    (hCut : CutExpansion U c) (f : d → ℝ) :
    4 * (Fintype.card k : ℝ) * c ^ 2 * (∑ i, (f i - mean f) ^ 2) ≤ energy U (weight f) := by
  obtain ⟨a, hA, hB⟩ := exists_median f
  have hPosS : positives (posAt a f) = Finset.univ.filter (fun i => a < f i) := by
    ext i
    simp [positives, posAt, lt_max_iff, sub_pos]
  have hNegS : positives (negAt a f) = Finset.univ.filter (fun i => f i < a) := by
    ext i
    simp [positives, negAt, lt_max_iff, sub_pos]
  have hp := nonnegative_diagonal_gap U c hc hCut (posAt a f) (fun _ => le_max_left _ _)
    (hPosS ▸ hB)
  have hn := nonnegative_diagonal_gap U c hc hCut (negAt a f) (fun _ => le_max_left _ _)
    (hNegS ▸ hA)
  have hE : energy U (weight (posAt a f)) + energy U (weight (negAt a f)) ≤
      energy U (weight f) := by
    rw [diagonal_energy, diagonal_energy, diagonal_energy]
    unfold ALTSpectralCoarea.quadratic
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (positive_negative_pair a (f x.1) (f x.2))
      (weights_nonneg U x)
  have hm := mul_le_mul_of_nonneg_left (mean_minimizes_squared f a)
    (by positivity : 0 ≤ 4 * (Fintype.card k : ℝ) * c ^ 2)
  have hTogether := (add_le_add hp hn).trans hE
  rw [← mul_add, ← Finset.sum_add_distrib] at hTogether
  simp only [posAt, negAt, positive_negative_squares] at hTogether
  exact hm.trans hTogether


end Papers.LowTotalDegree.BCSHalting.ALTDiagonalCheeger
