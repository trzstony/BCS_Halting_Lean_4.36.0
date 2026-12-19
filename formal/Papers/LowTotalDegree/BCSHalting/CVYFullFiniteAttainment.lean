module

public import Papers.LowTotalDegree.BCSHalting.CVYDepth
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Avoid a compactness or measurable-selection requirement: fix the
terminal depth first, then select one of the finitely many corner scores. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.CVYFullFiniteAttainment

open Finset

variable {A I : Type}

theorem finite_domination [Finite I] (score : A → ℝ) (c : I → A) (a₀ : A) :
    ∃ a : A, score a₀ ≤ score a ∧ ∀ i, score (c i) ≤ score a := by
  let _ : Fintype I := Fintype.ofFinite I
  let d : Option I → A := fun i => i.elim a₀ c
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Option I)).exists_max_image (score ∘ d)
    ⟨none, Finset.mem_univ _⟩
  refine ⟨d i, ?_, ?_⟩
  · exact hi none (Finset.mem_univ _)
  · intro j
    exact hi (some j) (Finset.mem_univ _)

variable [Fintype I]

theorem finite_weighted_lower (w a : I → ℝ) (F : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (h : ∀ i, a i ≤ F) :
    (∑ i, w i * a i) ≤ F := by
  calc
    _ ≤ ∑ i, w i * F := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = F := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- The terminal scalar argument needs the recurrence only before the chosen
terminal depth. Extend it beyond that depth by exact equality to reuse the
already checked infinite-sequence form. -/
theorem terminal_of_prefix (e : ℕ → ℝ) (d u B : ℝ) (K m : ℕ)
    (hB : 2 ≤ B) (hK : 2 * B ≤ (K : ℝ)) (hm : 0 < m)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (he : e 0 = 0)
    (h : ∀ j < CVY.terminalDepth K m,
      d ≤ (1 - 1 / (2 * (m : ℝ))) * e j + 1 / (2 * (m : ℝ)) * u +
        B * (e (j + 1) - e j)) :
    d ≤ (1 - 2 * (1 / (2 * (m : ℝ))) / 3) * e (CVY.terminalDepth K m) +
      4 * (1 / (2 * (m : ℝ))) / 3 * u := by
  let N := CVY.terminalDepth K m
  let γ : ℝ := 1 / (2 * (m : ℝ))
  let f : ℕ → ℝ := Nat.rec 0 fun j ej =>
    if j + 1 ≤ N then e (j + 1) else ej + (d - (1 - γ) * ej - γ * u) / B
  have hF (j : ℕ) (hj : j ≤ N) : f j = e j := by
    cases j with
    | zero => exact he.symm
    | succ j =>
      change (if j + 1 ≤ N then e (j + 1) else
        f j + (d - (1 - γ) * f j - γ * u) / B) = e (j + 1)
      exact ite_eq_left hj
  have hf (j : ℕ) : d ≤ (1 - γ) * f j + γ * u + B * (f (j + 1) - f j) := by
    by_cases hj : j + 1 ≤ N
    · rw [hF _ hj, hF _ (by omega)]
      exact h j (by omega)
    · change d ≤ (1 - γ) * f j + γ * u + B *
        ((if j + 1 ≤ N then e (j + 1) else
          f j + (d - (1 - γ) * f j - γ * u) / B) - f j)
      rw [ite_eq_right hj, add_sub_cancel_left, mul_div_cancel₀ _ (by linarith)]
      linarith
  have hT := CVY.mix_at_terminal_depth f d u B K m hB hK hm hd hu rfl hf
  have hFinal : f (CVY.terminalDepth K m) = e (CVY.terminalDepth K m) := hF N le_rfl
  rwa [hFinal] at hT

end Papers.LowTotalDegree.BCSHalting.CVYFullFiniteAttainment
