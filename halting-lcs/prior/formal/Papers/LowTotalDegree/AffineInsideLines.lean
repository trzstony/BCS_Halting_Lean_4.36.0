module

public import Papers.LowTotalDegree.AffineLineSimulation
import Mathlib.Tactic

/-! The conditional line law is also uniform among lines contained in the flat. -/

@[expose] public section

namespace Papers.LowTotalDegree.AffineSpaces

open Finset EndToEnd Function

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}

local notation "V" j => (Fin j → F)

/-- Images of all lines in the affine coordinates are exactly all ambient lines inside the flat. -/
lemma image_lines_eq_inside {a : (V m)} {L : (V k) →ₗ[F] (V m)} (hL : Injective L) :
    (lines (F := F) (m := k)).image (fun T => T.image (fun z => a + L z)) =
      (lines (F := F) (m := m)).filter (fun T => T ⊆ flat a L) := by
  classical
  ext T
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨T', hT', rfl⟩
    obtain ⟨x, v, hv, rfl⟩ := mem_lines.mp hT'
    let y := x + v
    have hv' : y - x = v := by unfold y; abel
    have hxy : x ≠ y := fun h => hv (by rw [← hv', ← h, sub_self])
    have hc : (a + L y) - (a + L x) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hxy (flat_inj hL h.symm))
    constructor
    · rw [← hv', chart_line]
      exact mem_lines.mpr ⟨_, _, hc, rfl⟩
    · exact image_subset_image (subset_univ _)
  · rintro ⟨hT, hSub⟩
    obtain ⟨x,v,hv,rfl⟩ := mem_lines.mp hT
    let y := x + v
    have hx : x ∈ flat a L := hSub (mem_line.mpr ⟨0, by simp⟩)
    have hy : y ∈ flat a L := hSub (mem_line.mpr ⟨1, by simp [y]⟩)
    obtain ⟨u,hu⟩ := mem_flat.mp hx
    obtain ⟨w,hw⟩ := mem_flat.mp hy
    have huw : w - u ≠ 0 := sub_ne_zero.mpr (fun h => by
      rw [h, hu] at hw
      have hz : x + 0 = x + v := by simpa [y] using hw
      exact hv (add_left_cancel hz).symm)
    have hyv : y - x = v := by unfold y; abel
    exact ⟨line u (w - u), mem_lines.mpr ⟨_, _, huw, rfl⟩, by
      rw [chart_line, hu, hw, hyv]⟩

/-- A uniform distinct pair in a flat gives a uniform line among the lines it contains. -/
theorem pairAverage_uniform_inside {a : (V m)} {L : (V k) →ₗ[F] (V m)}
    (hL : Injective L) (hk : 1 ≤ k) (f : Finset (V m) → ℝ) :
    pairAverage (flat a L) (fun p => f (line p.1 (p.2 - p.1))) =
      (∑ T ∈ (lines (F := F) (m := m)).filter (fun T => T ⊆ flat a L), f T) /
        ((lines (F := F) (m := m)).filter (fun T => T ⊆ flat a L)).card := by
  classical
  let φ : (V k) ↪ (V m) := ⟨fun z => a + L z, flat_inj hL⟩
  have ht : pairAverage (flat a L) (fun p => f (line p.1 (p.2 - p.1))) =
      pairAverage univ (fun p => f ((line p.1 (p.2 - p.1)).image φ)) := by
    change pairAverage (univ.image φ) _ = _
    unfold pairAverage
    rw [offDiag_image, sum_map, card_image_of_injective _ φ.injective]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    exact congrArg f (chart_line p.1 p.2).symm
  rw [ht, ← line_average_eq_pairAverage hk (fun T => f (T.image φ)),
    ← image_lines_eq_inside hL]
  change _ = (∑ T ∈ (lines (F := F) (m := k)).image (Finset.image φ), f T) /
    ((lines (F := F) (m := k)).image (Finset.image φ)).card
  have hφ := Finset.image_injective φ.injective
  rw [card_image_of_injective _ hφ, sum_image (fun _ _ _ _ h => hφ h)]
  simp only [lineLaw]
  simp_rw [ite_mul, zero_mul, one_div_mul_eq_div]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_div]

end Papers.LowTotalDegree.AffineSpaces
