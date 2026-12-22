module

public import Papers.LowTotalDegree.GridCMSRobustnessStep
public import Papers.LowTotalDegree.GridDistanceCeiling
public import Papers.LowTotalDegree.GridRSRecurrenceConstants
import Mathlib.Tactic

/-! The CMS factor for a grouped tensor code is at most thirteen under
the manuscript's field-size hypothesis. Rounding the group distance to an
integer count only improves this factor. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset
open scoped BigOperators

variable {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]

omit [Nonempty A] [Fintype K] in
theorem grouped_distance_at_least (C : Submodule K (A → K)) (α : ℝ) (hα : 0 ≤ 1 - α)
    (hDist : ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 1 - α ≤ distance f g) (b : ℕ) :
    ∀ f ∈ tensorGridSubmodule C (Fin b), ∀ g ∈ tensorGridSubmodule C (Fin b),
      f ≠ g → (1 - α) ^ b ≤ distance f g := by
  intro f hf g hg hne
  exact distance_tensor_ge hα hDist ((tensorGridSubmodule_fin C f).1 hf)
    ((tensorGridSubmodule_fin C g).1 hg) hne

theorem grouped_hyperplane_factor (A' : Type) [Fintype A'] [Nonempty A']
    (m b q d : ℕ) (α : ℝ) (hα : 0 ≤ α) (hSmall : 64 * (m : ℝ) * α ≤ 1)
    (hm : 0 < m) (hPad : b * q ≤ 2 * m) (hdist : (1 - α) ^ b ≤ (d : ℝ) / Fintype.card A') :
    12 / (((d : ℝ) / Fintype.card A') ^ q) ≤ 13 := by
  have hτ₀ : 0 < (1 - α) ^ (b * q) :=
    (hyperplane_factor_thirteen m (b*q) α hα hSmall hPad).1
  have hτ := (hyperplane_factor_thirteen m (b*q) α hα hSmall hPad).2
  rw [pow_mul] at hτ₀ hτ
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hScale := mul_le_mul_of_nonneg_right hM hα
  have hBase : (0 : ℝ) ≤ 1 - α := by linarith only [hSmall, hScale]
  have hb : 0 ≤ (1 - α) ^ b := pow_nonneg hBase _
  have hP := pow_le_pow_left₀ hb hdist q
  exact (div_le_div_of_nonneg_left (by norm_num) hτ₀ hP).trans hτ

end Papers.LowTotalDegree.Grid
