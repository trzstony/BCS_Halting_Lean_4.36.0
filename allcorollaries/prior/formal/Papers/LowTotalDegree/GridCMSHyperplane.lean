module

public import Papers.LowTotalDegree.GridCMSFit
public import Papers.LowTotalDegree.GridCMSDensity
import Mathlib.Tactic

/-! Hyperplane robustness with the manuscript's exact constant 12. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F K : Type} [DecidableEq D] [Fintype D] [Nonempty D] [Fintype F]
  [Nonempty F] [Field K]

omit [Nonempty F] [Field K] in
private theorem cms_grid_distance_count (f g : F → K) [DecidableEq K] :
    distance f g = ((univ.filter (fun x => f x ≠ g x)).card : ℝ) / Fintype.card F := by
  rw [distance, Fintype.expect_eq_sum_div_card]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = g x <;> simp [h, mismatch]

set_option maxHeartbeats 700000 in
-- Combine the actual conflict graph counting and interpolation, never assuming robustness.
open scoped Classical in
theorem grid_cms_hyperplane (hm : 3 ≤ Fintype.card D)
    (C : Submodule K (F → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    {d : ℕ} (hd₀ : 0 < d) (hd₁ : d ≤ Fintype.card F)
    (hCcard : ∀ f g : C, f ≠ g →
      (univ.filter (fun a => f.val a = g.val a)).card + d ≤ Fintype.card F)
    (g : GridPlane D F → (D → F) → K) (hg : planeLegal (↑C : Set (F → K)) g)
    (f : (D → F) → K) :
    ∃ v : (D → F) → K, (∀ i x, (fun a => v (update x i a)) ∈ C) ∧
      distance f v ≤
        (12 / ((d : ℝ) / Fintype.card F) ^ Fintype.card D) * (𝔼 h, planeError g f h) := by
  let m := Fintype.card D
  let n := Fintype.card F
  let τ := (d : ℝ) / n
  let L := (planeHeavy g d).card
  let z := (L : ℝ) / ((m : ℝ) * n)
  let ρ := 𝔼 h, planeError g f h
  let total := ∑ h, planeError g f h
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hτ : 0 < τ := div_pos (by exact_mod_cast hd₀) hn
  have hτ₁ : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd₁) hn.le
  have hz : 0 ≤ z := by positivity
  have hρ : 0 ≤ ρ := expect_nonneg fun h _ => expect_nonneg fun x _ => mismatch_nonneg _ _
  have hCabs (u : F → K) (hu : u ∈ C) (w : F → K) (hw : w ∈ C) (hne : u ≠ w) :
      d ≤ (univ.filter (fun a => u a ≠ w a)).card := by
    have hb := hCcard ⟨u, hu⟩ ⟨w, hw⟩ (fun he => hne (congrArg Subtype.val he))
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := fun a => u a = w a)
    simp only [card_univ] at hsum
    change (univ.filter (fun a => u a = w a)).card + d ≤ Fintype.card F at hb
    change d ≤ (univ.filter (fun a => ¬ u a = w a)).card
    exact Nat.le_of_add_le_add_left (hb.trans_eq hsum.symm)
  have hCrel (u : F → K) (hu : u ∈ C) (w : F → K) (hw : w ∈ C) (hne : u ≠ w) :
      τ ≤ distance u w := by
    rw [cms_grid_distance_count]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hCabs u hu w hw hne) hn.le
  have hgraph (p q : GridPlane D F) (hpq : planeConflict g p q) :
      (m - 2) * d ≤ planeDegree g p + planeDegree g q :=
    planeConflict_degree_sum (↑C : Set (F → K)) hCabs g hg hpq
  have hρeq : ρ = total / ((m : ℝ) * n) := by
    unfold ρ total
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
  have hm₁ : 1 ≤ m := by omega
  have hm₂ : 2 ≤ m := by omega
  have hheavy : (L : ℝ) * ((m : ℝ) - 2) * d ≤ 2 * (↑(∑ h, planeDegree g h) : ℝ) := by
    have h := planeHeavy_card_bound g d
    change L * ((m - 2) * d) ≤ 2 * ∑ h, planeDegree g h at h
    have hc : ((L * ((m - 2) * d) : ℕ) : ℝ) ≤ (((2 * ∑ h, planeDegree g h) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub hm₂] at hc
    rw [← Nat.cast_sum] at hc
    simpa only [mul_assoc] using hc
  have hcount := plane_count_contradictions hτ.le hCrel g hg f
  change (↑(∑ h, planeDegree g h) : ℝ) * τ ^ (m - 2) ≤
    2 * (((m - 1 : ℕ) : ℝ) * (n : ℝ)) * total at hcount
  rw [Nat.cast_sub hm₁] at hcount
  have hcv : ((m : ℝ) - 2) / (4 * ((m : ℝ) - 1)) * τ ^ (m - 1) * z ≤ ρ := by
    rw [hρeq]
    exact cms_cover_density (m := m) hm (d := (d : ℝ)) hn (by positivity)
      hheavy (by simpa only [Nat.cast_one] using hcount)
  obtain ⟨v, hv, hvSmall⟩ : ∃ v : (D → F) → K, (∀ i x, (fun a => v (update x i a)) ∈ C) ∧
      (z < (((m : ℝ) - 1) / (m : ℝ)) * τ → distance f v ≤ ρ + z) := by
    by_cases hs : z < (((m : ℝ) - 1) / (m : ℝ)) * τ
    · have hLc : (L : ℝ) < ((m : ℝ) - 1) * d := cms_small_cover_count hm₀ hn hs
      have hcast : (L : ℝ) < (((m - 1) * d : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hm₁, Nat.cast_one]
        exact hLc
      have hL : L < (m - 1) * d := by exact_mod_cast hcast
      obtain ⟨v, hv, hfit⟩ := cms_light_planes_interpolate C hconst g hg hd₁ hCcard hgraph hL
      exact ⟨v, hv, fun _ => cms_interpolated_error g f v d hfit⟩
    · exact ⟨fun _ => 0, fun _ _ => C.zero_mem, fun h => (hs h).elim⟩
  refine ⟨v, hv, ?_⟩
  have hv₁ : distance f v ≤ 1 := by
    rw [← Fintype.expect_const (ι := D → F) (1 : ℝ)]
    exact expect_le_expect fun x _ => mismatch_le_one _ _
  exact cms_hyperplane_constant hm hτ hτ₁ hρ hz hv₁ hcv hvSmall

end Papers.LowTotalDegree.Grid
