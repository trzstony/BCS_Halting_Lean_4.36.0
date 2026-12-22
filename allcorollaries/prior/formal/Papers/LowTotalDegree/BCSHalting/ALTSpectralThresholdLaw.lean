module

public import Papers.LowTotalDegree.BCSHalting.BaseSpectralLayer
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-! Finite interval threshold measure for ALT Lemma 2.3. Adding one
sentinel coordinate fixes the total mass of the interval without
introducing analytic measure partitions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralThresholdLaw

open Finset BaseSpectralLayer

variable {I : Type} [Fintype I] [DecidableEq I]

def clipped (a b x : ℝ) : ℝ := max 0 (min (b - a) (x - a))

theorem clipped_nonneg (a b x : ℝ) : 0 ≤ clipped a b x := le_max_left _ _

theorem clipped_le (a b x : ℝ) (hab : a ≤ b) : clipped a b x ≤ b - a :=
  max_le (sub_nonneg.mpr hab) (min_le_left _ _)

theorem clipped_lipschitz (a b x y : ℝ) : |clipped a b x - clipped a b y| ≤ |x - y| := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      clipped a b x ≤ clipped a b y ∧ clipped a b y - clipped a b x ≤ y - x := by
    constructor
    · exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right hxy _))
    · unfold clipped
      rcases le_total (b - a) (x - a) with hx | hx
      · rw [min_eq_left hx, min_eq_left (hx.trans (sub_le_sub_right hxy _)), sub_self]
        exact sub_nonneg.mpr hxy
      · rw [min_eq_right hx]
        rcases le_total (b - a) (y - a) with hy | hy
        · rw [min_eq_left hy]
          rcases le_total 0 (x - a) with h₀ | h₀
          · rw [max_eq_right h₀, max_eq_right (h₀.trans hx)]
            linarith
          · rw [max_eq_left h₀, sub_zero]
            exact max_le (sub_nonneg.mpr hxy) (by linarith)
        · rw [min_eq_right hy]
          rcases le_total 0 (x - a) with h₀ | h₀
          · rw [max_eq_right h₀, max_eq_right (h₀.trans (sub_le_sub_right hxy _))]
            linarith
          · rw [max_eq_left h₀, sub_zero]
            exact max_le (sub_nonneg.mpr hxy) (by linarith)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (h x y hxy).1),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h x y hxy).2
  · rw [abs_of_nonneg (sub_nonneg.mpr (h y x hyx).1), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (h y x hyx).2

theorem threshold_iff (a b x s : ℝ) (ha : a < s) (hb : s ≤ b) :
    s - a ≤ clipped a b x ↔ s ≤ x := by
  rw [clipped, le_max_iff, le_min_iff]
  have hn : ¬ s - a ≤ 0 := by linarith
  rw [or_iff_right hn, and_iff_right (sub_le_sub_right hb _)]
  exact sub_le_sub_iff_right _

/-- An actual interval probability law before dividing by interval length.
A positive mass is realized by a single common threshold for all labels. -/
structure IntervalLaw (a b : ℝ) (v : I → ℝ) where
  mass : Finset (Option I) → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : ∑ S, mass S = b - a
  realized : ∀ S, 0 < mass S → ∃ s, a < s ∧ s ≤ b ∧
    ∀ i, some i ∈ S ↔ s ≤ v i
  pair : ∀ i j, (∑ S, mass S * |bit S (some i) - bit S (some j)|) =
    |clipped a b (v i) - clipped a b (v j)|

theorem exists_intervalLaw (a b : ℝ) (hab : a < b) (v : I → ℝ) :
    Nonempty (IntervalLaw a b v) := by
  let q : Option I → ℝ := fun i => i.elim (b - a) (fun i => clipped a b (v i))
  have hq (i : Option I) : 0 ≤ q i := by
    cases i
    · exact sub_nonneg.mpr hab.le
    · exact clipped_nonneg _ _ _
  obtain ⟨T⟩ := exists_law q hq
  let p (S : Finset (Option I)) : ℝ := T.mass S * bit S none
  have hp (S : Finset (Option I)) : 0 ≤ p S := mul_nonneg (T.nonneg S) (bit_nonneg _ _)
  have hqMax (i : Option I) : q i ≤ q none := by
    cases i
    · exact le_rfl
    · exact clipped_le _ _ _ hab.le
  refine ⟨⟨p, hp, T.marginal none, ?_, ?_⟩⟩
  · intro S hS
    have hsent : none ∈ S := by
      by_contra hn
      simp only [p, bit, ite_eq_right hn, mul_zero, lt_irrefl] at hS
    have hMass : 0 < T.mass S := by simpa only [p, bit, ite_eq_left hsent, mul_one] using hS
    let V := S.image q
    have hnV : V.Nonempty := (show S.Nonempty from ⟨none, hsent⟩).image _
    let d := V.min' hnV
    obtain ⟨i₀, hi₀, hd⟩ := Finset.mem_image.mp (Finset.min'_mem V hnV)
    have hUpper (i : Option I) : i ∈ S ↔ d ≤ q i := by
      exact ⟨fun hi => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi),
        fun hi => T.upstairs S hMass i₀ i (hd ▸ hi) hi₀⟩
    have hAbove : 0 < d := by
      have h := Finset.single_le_sum (s := Finset.univ) (a := S)
        (f := fun C => T.mass C * bit C i₀) (fun C _ => mul_nonneg (T.nonneg C) (bit_nonneg C i₀))
        (Finset.mem_univ S)
      rw [T.marginal, bit, ite_eq_left hi₀, mul_one, hd] at h
      exact hMass.trans_le h
    have hBelow : d ≤ b - a := (hUpper none).mp hsent
    refine ⟨a + d, by linarith, by linarith, fun i => ?_⟩
    rw [hUpper]
    have hThreshold := threshold_iff a b (v i) (a + d) (by linarith) (by linarith)
    simpa only [q, Option.elim_some, add_sub_cancel_left] using hThreshold
  · intro i j
    change _ = |q (some i) - q (some j)|
    rw [← T.separation (some i) (some j)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hM : T.mass S = 0
    · simp only [p, hM, zero_mul]
    have hpos : 0 < T.mass S := lt_of_le_of_ne (T.nonneg S) (Ne.symm hM)
    by_cases hs : none ∈ S
    · simp only [p, bit, ite_eq_left hs, mul_one]
    · have hn (i : I) : some i ∉ S := fun hi => hs (T.upstairs S hpos _ _ (hqMax _) hi)
      simp only [p, bit, ite_eq_right (hn i), ite_eq_right (hn j), sub_self, abs_zero, mul_zero]

end Papers.LowTotalDegree.BCSHalting.ALTSpectralThresholdLaw
