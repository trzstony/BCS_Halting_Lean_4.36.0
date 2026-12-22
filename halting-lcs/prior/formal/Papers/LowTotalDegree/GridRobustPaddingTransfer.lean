module

public import Papers.LowTotalDegree.GridRSPaddingLoss
import Mathlib.Tactic

/-! Robustness on a padded grid transfers back with precisely the
retained-coordinate fraction, by slicing the padded codeword. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {A K : Type} [Fintype A] [Nonempty A] [Field K]
variable (C : Submodule K (A → K)) (code : Finset (A → K)) (hcode : code.Nonempty)

def UniformRobustness (D : Type) [Fintype D] [DecidableEq D] (R : ℝ) : Prop :=
  ∀ f : (D → A) → K, ∃ v ∈ tensorGridSubmodule C D,
    distance f v ≤ R * 𝔼 i : D, axisLossAt code hcode f i

theorem uniform_robustness_padding {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    [DecidableEq I] [DecidableEq J] (hConst : ∀ s, (fun _ : A => s) ∈ code)
    (R : ℝ) (h : UniformRobustness C code hcode (I ⊕ J) R) :
    UniformRobustness C code hcode I
      (R * ((Fintype.card I : ℝ) / (Fintype.card I + Fintype.card J))) := by
  intro f
  obtain ⟨v, hv, hdist⟩ := h (padded (J := J) f)
  obtain ⟨w, hw, hd⟩ := padded_slice_no_worse C f v hv
  refine ⟨w, hw, hd.trans ?_⟩
  rw [padded_axis_mean code hcode hConst] at hdist
  simpa only [mul_assoc] using hdist

end Papers.LowTotalDegree.Grid
