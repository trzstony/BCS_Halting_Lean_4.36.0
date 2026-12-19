module

public import Papers.LowTotalDegree.BCSHalting.ALTSpectralThresholdLaw
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite weighted coarea with a single threshold for a direct sum of
unrelated eigenvalue lists. The two finite Cauchy weights are the active
pair mass and the original quadratic energy. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.ALTSpectralCoarea

open Finset BaseSpectralLayer ALTSpectralThresholdLaw

variable {I : Type} [Fintype I] [DecidableEq I]

def quadratic (w : I × I → ℝ) (v : I → ℝ) : ℝ :=
  ∑ x, w x * (v x.1 - v x.2) ^ 2

def cut (v : I → ℝ) (s : ℝ) : Finset I := Finset.univ.filter (fun i => s ≤ v i)

def boundary (w : I × I → ℝ) (S : Finset I) : ℝ :=
  ∑ x, w x * |bit S x.1 - bit S x.2|

def supportWeight (w : I × I → ℝ) (v : I → ℝ) (a : ℝ) (x : I × I) : ℝ :=
  if a ≤ v x.1 ∨ a ≤ v x.2 then w x else 0

def activeMass (w : I × I → ℝ) (v : I → ℝ) (a : ℝ) : ℝ :=
  ∑ x, supportWeight w v a x

omit [Fintype I] in
theorem clipped_eq_zero_of_le {x a b : ℝ} (hx : x ≤ a) : clipped a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

omit [DecidableEq I] in
theorem clippedEnergy_le (w : I × I → ℝ) (hw : ∀ x, 0 ≤ w x) (v : I → ℝ)
    (a b : ℝ) :
    (∑ x : I × I, w x * |clipped a b (v x.1) - clipped a b (v x.2)|) ≤
      √(activeMass w v a) * √(quadratic w v) := by
  let p := supportWeight w v a
  let t (x : I × I) : ℝ := w x * (v x.1 - v x.2)^2
  have hp (x : I × I) : 0 ≤ p x := by
    unfold p supportWeight
    split
    · exact hw x
    · exact le_rfl
  have ht (x : I × I) : 0 ≤ t x := mul_nonneg (hw x) (sq_nonneg _)
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le Finset.univ hp ht)
  apply Finset.sum_le_sum
  intro x _
  by_cases h : a ≤ v x.1 ∨ a ≤ v x.2
  · change _ ≤ √(supportWeight w v a x) * √(w x * (v x.1 - v x.2)^2)
    rw [supportWeight, ite_eq_left h, Real.sqrt_mul (hw x), ← mul_assoc,
      Real.mul_self_sqrt (hw x), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (clipped_lipschitz _ _ _ _) (hw x)
  · push Not at h
    rw [clipped_eq_zero_of_le h.1.le, clipped_eq_zero_of_le h.2.le]
    simp [supportWeight, not_le.mpr h.1, not_le.mpr h.2]

theorem exists_threshold (w : I × I → ℝ) (hw : ∀ x, 0 ≤ w x) (v : I → ℝ)
    (a b : ℝ) (hab : a < b) :
    ∃ s, a < s ∧ s ≤ b ∧
      (b - a) * boundary w (cut v s) ≤ √(activeMass w v a) * √(quadratic w v) := by
  obtain ⟨L⟩ := exists_intervalLaw a b hab v
  let e (S : Finset (Option I)) : ℝ := ∑ x : I × I,
    w x * |bit S (some x.1) - bit S (some x.2)|
  have hMean : (∑ S, L.mass S * e S) =
      ∑ x : I × I, w x * |clipped a b (v x.1) - clipped a b (v x.2)| := by
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [← L.pair x.1 x.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  let C := √(activeMass w v a) * √(quadratic w v)
  have hMean' : (∑ S, L.mass S * e S) ≤ C :=
    hMean.le.trans (clippedEnergy_le w hw v a b)
  have hS : ∃ S, 0 < L.mass S ∧ (b - a) * e S ≤ C := by
    by_contra! h
    let B := C / (b - a)
    have hba : 0 < b-a := sub_pos.mpr hab
    have hm (S : Finset (Option I)) : L.mass S * B ≤ L.mass S * e S := by
      by_cases hs : 0 < L.mass S
      · have hlt : B < e S := (div_lt_iff₀ hba).2 (by simpa [mul_comm] using h S hs)
        exact (mul_lt_mul_of_pos_left hlt hs).le
      · have hz := le_antisymm (le_of_not_gt hs) (L.nonneg S)
        simp [hz]
    have hn : ∃ S, 0 < L.mass S := by
      by_contra! hneg
      have hz : (∑ S, L.mass S) ≤ 0 := Finset.sum_nonpos fun S _ => hneg S
      rw [L.total] at hz
      linarith
    obtain ⟨S, hs⟩ := hn
    have hlt : B < e S := (div_lt_iff₀ hba).2 (by simpa [mul_comm] using h S hs)
    have hsums := Finset.sum_lt_sum (s := Finset.univ) (fun S _ => hm S)
      ⟨S, Finset.mem_univ S, mul_lt_mul_of_pos_left hlt hs⟩
    rw [← Finset.sum_mul, L.total] at hsums
    have hCB : (b-a) * B = C := by dsimp [B]; field_simp
    rw [hCB] at hsums
    linarith
  obtain ⟨S, hSpos, hSC⟩ := hS
  obtain ⟨s, ha, hb, hcut⟩ := L.realized S hSpos
  refine ⟨s, ha, hb, ?_⟩
  have hbiteq (i : I) : bit S (some i) = bit (cut v s) i := by
    simp [BaseSpectralLayer.bit, cut, hcut i]
  simpa only [e, boundary, hbiteq] using hSC

end Papers.LowTotalDegree.BCSHalting.ALTSpectralCoarea
