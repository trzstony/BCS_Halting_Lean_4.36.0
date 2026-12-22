module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Independent local witnesses remove any block-count loss from a
uniform estimate for block-diagonal contractions. -/
@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.LocalizeSuprema
open Set Finset
open scoped BigOperators
variable {Y : Type} [Fintype Y]

theorem weighted_sup_le (V : Y → Type) [∀ y, Nonempty (V y)] (μ : Y → ℝ)
    (hμ : ∀ y, 0 ≤ μ y) (err : (y : Y) → V y → ℝ)
    (_hB : ∀ y, BddAbove (range (err y))) (β : ℝ)
    (hglobal : ∀ x : (y : Y) → V y, (∑ y, μ y * err y (x y)) ≤ β) :
    (∑ y, μ y * sSup (range (err y))) ≤ β := by
  classical
  let total := ∑ y, μ y
  have htotal : 0 ≤ total := sum_nonneg (fun y _ => hμ y)
  apply le_of_forall_pos_le_add
  intro ε hε
  let e := ε / (total + 1)
  have he : 0 < e := div_pos hε (by linarith)
  have ha (y : Y) : ∃ x, sSup (range (err y)) ≤ err y x + e := by
    obtain ⟨v, hv, hlt⟩ := exists_lt_of_lt_csSup (range_nonempty (err y))
      (show sSup (range (err y)) - e < sSup (range (err y)) by linarith)
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, by linarith⟩
  choose x hx using ha
  have hs := sum_le_sum (fun y (_ : y ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hx y) (hμ y))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hs
  have hEt : total * e ≤ ε := by
    unfold e
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < total + 1)).mpr
    nlinarith
  have ht := hglobal x
  exact hs.trans (add_le_add ht hEt)

/-- Both local inequalities can share one slack whose weighted mean
is the sum of the global slacks. Zero is an available witness in both
families. -/
theorem simultaneous_slack (V W : Y → Type) [∀ y, Nonempty (V y)]
    [∀ y, Nonempty (W y)] (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (errV : (y : Y) → V y → ℝ) (errW : (y : Y) → W y → ℝ)
    (hBV : ∀ y, BddAbove (range (errV y))) (hBW : ∀ y, BddAbove (range (errW y)))
    (hzeroV : ∀ y, ∃ x, 0 ≤ errV y x) (hzeroW : ∀ y, ∃ x, 0 ≤ errW y x)
    (βV βW : ℝ) (hV : ∀ x : (y : Y) → V y, (∑ y, μ y * errV y (x y)) ≤ βV)
    (hW : ∀ x : (y : Y) → W y, (∑ y, μ y * errW y (x y)) ≤ βW) :
    ∃ ρ : Y → ℝ, (∀ y, 0 ≤ ρ y) ∧ (∑ y, μ y * ρ y) ≤ βV + βW ∧
      (∀ y x, errV y x ≤ ρ y) ∧ ∀ y x, errW y x ≤ ρ y := by
  let ρ y := sSup (range (errV y)) + sSup (range (errW y))
  have hv (y : Y) : 0 ≤ sSup (range (errV y)) := by
    obtain ⟨x, hx⟩ := hzeroV y
    exact hx.trans (le_csSup (hBV y) (mem_range_self x))
  have hw (y : Y) : 0 ≤ sSup (range (errW y)) := by
    obtain ⟨x, hx⟩ := hzeroW y
    exact hx.trans (le_csSup (hBW y) (mem_range_self x))
  refine ⟨ρ, fun y => add_nonneg (hv y) (hw y), ?_, ?_, ?_⟩
  · unfold ρ
    simp only [mul_add, sum_add_distrib]
    exact add_le_add (weighted_sup_le V μ hμ errV hBV βV hV)
      (weighted_sup_le W μ hμ errW hBW βW hW)
  · intro y x
    exact (le_csSup (hBV y) (mem_range_self x)).trans (le_add_of_nonneg_right (hw y))
  · intro y x
    exact (le_csSup (hBW y) (mem_range_self x)).trans (le_add_of_nonneg_left (hv y))

/-- A global bound on selected local witnesses bounds each local range
when the other blocks admit zero-error witnesses. -/
theorem bounded_from_global (V : Y → Type) (err : (y : Y) → V y → ℝ)
    (z : (y : Y) → V y) (hz : ∀ y, err y (z y) = 0) (β : ℝ)
    (h : ∀ x : (y : Y) → V y, (∑ y, err y (x y)) ≤ β) (y : Y) :
    BddAbove (range (err y)) := by
  classical
  refine ⟨β, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hh := h (Function.update z y x)
  rw [Finset.sum_eq_single_of_mem y (mem_univ _) (fun j _ hj => ?_),
    Function.update_self] at hh
  · exact hh
  · rw [Function.update_of_ne hj, hz]

end Papers.LowTotalDegree.BCSHalting.LocalizeSuprema
