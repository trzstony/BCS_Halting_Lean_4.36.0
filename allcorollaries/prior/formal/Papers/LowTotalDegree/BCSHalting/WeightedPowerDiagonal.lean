module

public import Papers.LowTotalDegree.BCSHalting.WeightedUniformSmoothing
public import Papers.LowTotalDegree.BCSHalting.SmoothingDiagonal
import Mathlib.Tactic

/-! Transfer of bounded-vector comparisons to one depth chosen for all functions. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.WeightedPowerDiagonal

open Filter Set WeightedUniformSmoothing WeightedCutHilbert
open scoped Topology

variable {X : ℕ → Type} [∀ i, Fintype (X i)]

/-- If every selection has a limit bounded above by a common value, then the finite
coordinate suprema eventually obey that value with any positive slack. -/
theorem eventual_sup_bound {V : ℕ → Type} [∀ i, Nonempty (V i)]
    (l : Filter ℕ) (err : ∀ i, V i → ℝ) (a ε : ℝ) (hε : 0 < ε)
    (h : ∀ f : ∀ i, V i, ∃ b ≤ a, Tendsto (fun i => err i (f i)) l (𝓝 b)) :
    ∀ᶠ i in l, sSup (range (err i)) ≤ a + ε := by
  classical
  have hs (i : ℕ) : ∃ x : V i, (¬ ∀ y, err i y ≤ a + ε) → a + ε < err i x := by
    by_cases hi : ∀ y, err i y ≤ a + ε
    · exact ⟨Classical.choice inferInstance, fun hf => (hf hi).elim⟩
    · push Not at hi
      obtain ⟨x, hx⟩ := hi
      exact ⟨x, fun _ => hx⟩
  choose x hx using hs
  obtain ⟨b, hb, ht⟩ := h x
  have hstrict : b < a + ε := lt_of_le_of_lt hb (lt_add_of_pos_right a hε)
  filter_upwards [(tendsto_order.mp ht).2 (a + ε) hstrict] with i hi
  apply csSup_le (range_nonempty _)
  rintro y ⟨z, rfl⟩
  by_contra! hz
  exact (not_lt_of_ge hi.le) (hx i (fun hforall => (not_lt_of_ge (hforall z)) hz))

def powerDistance (μ : ∀ i, X i → ℝ)
    (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ))
    (i j k : ℕ) (f : Test (X := X) i) : ℝ :=
  ‖measureVector (μ i) ((T i ^ j) f.1 - (T i ^ k) f.1)‖

/-- Pass from all fixed-power comparison limits to one variable depth uniform
over the bounded test cube. -/
theorem exists_uniform_depth (l : Filter ℕ) (hl : Tendsto id l atTop)
    (μ : ∀ i, X i → ℝ) (T : ∀ i, (X i → ℝ) →ₗ[ℝ] (X i → ℝ)) (r : ℝ)
    (hBd : ∀ i j k, BddAbove (range (powerDistance μ T i j k)))
    (hLimits : ∀ j k, 1 ≤ j → j ≤ k → ∀ f : ∀ i, Test (X := X) i,
      ∃ b ≤ r ^ j, Tendsto (fun i => powerDistance μ T i j k (f i)) l (𝓝 b)) :
    ∃ depth : ℕ → ℕ, Tendsto depth l atTop ∧ (∀ i, depth i ≤ i) ∧
      ∀ i j, 1 ≤ j → j ≤ depth i → ∀ f : Test (X := X) i,
        powerDistance μ T i j (depth i) f ≤ r ^ j + 1 / ((depth i : ℝ) + 1) := by
  let E (i j k : ℕ) := sSup (range (powerDistance μ T i j k))
  obtain ⟨d, hd, hle, hGood⟩ := SmoothingDiagonal.exists_depth l hl E r
    (fun j k hj hjk ε hε =>
      eventual_sup_bound l (fun i => powerDistance μ T i j k) (r ^ j) ε hε (hLimits j k hj hjk))
  refine ⟨d, hd, hle, fun i j hj hjd f => ?_⟩
  exact (le_csSup (hBd i j _) (mem_range_self f)).trans (hGood i j (d i) hj hjd le_rfl)

end Papers.LowTotalDegree.BCSHalting.WeightedPowerDiagonal
