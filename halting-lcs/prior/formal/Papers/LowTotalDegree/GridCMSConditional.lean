module

public import Papers.LowTotalDegree.GridCMSHyperplane
public import Papers.LowTotalDegree.GridTensorGroups
import Mathlib.Tactic

/-! The CMS local loss is the distance to the smaller tensor code on the
actual free coordinates of each hyperplane. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F K : Type} [DecidableEq D] [Fintype D] [Nonempty D] [Fintype F]
  [Nonempty F] [Field K] [Fintype K]

/-- Tensor-code membership on the plane only. Outside values do not matter. -/
def planeLocal (C : Submodule K (F → K)) (h : GridPlane D F)
    (f : (D → F) → K) : Prop :=
  ∀ i x, i ≠ h.1 → x h.1 = h.2 → (fun a => f (update x i a)) ∈ C

open scoped Classical in
noncomputable def planeCandidates (C : Submodule K (F → K)) (h : GridPlane D F) :
    Finset ((D → F) → K) := univ.filter (planeLocal C h)

omit [Nonempty D] [Nonempty F] in
theorem planeCandidates_mem {C : Submodule K (F → K)} {h : GridPlane D F}
    {f : (D → F) → K} : f ∈ planeCandidates C h ↔ planeLocal C h f := by
  simp [planeCandidates]

omit [Nonempty D] [Nonempty F] in
theorem planeCandidates_nonempty (C : Submodule K (F → K)) (h : GridPlane D F) :
    (planeCandidates C h).Nonempty :=
  ⟨0, planeCandidates_mem.mpr fun _ _ _ _ => C.zero_mem⟩

noncomputable def planeNearestLoss (C : Submodule K (F → K)) (f : (D → F) → K)
    (h : GridPlane D F) : ℝ :=
  (planeCandidates C h).inf' (planeCandidates_nonempty C h)
    (fun g => 𝔼 x, mismatch (f (planeProject h x)) (g (planeProject h x)))

set_option maxHeartbeats 350000 in
-- Each minimizing local word is chosen once before applying the graph argument.
open scoped Classical in
theorem grid_cms_nearest_hyperplane (hm : 3 ≤ Fintype.card D)
    (C : Submodule K (F → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    {d : ℕ} (hd₀ : 0 < d) (hd₁ : d ≤ Fintype.card F)
    (hCcard : ∀ f g : C, f ≠ g →
      (univ.filter (fun a => f.val a = g.val a)).card + d ≤ Fintype.card F)
    (f : (D → F) → K) :
    ∃ v ∈ tensorGridSubmodule C D, distance f v ≤
      (12 / ((d : ℝ) / Fintype.card F) ^ Fintype.card D) * 𝔼 h, planeNearestLoss C f h := by
  have he (h : GridPlane D F) : ∃ w ∈ planeCandidates C h,
      planeNearestLoss C f h = 𝔼 x, mismatch (f (planeProject h x)) (w (planeProject h x)) :=
    exists_mem_eq_inf' (planeCandidates_nonempty C h) _
  choose g hg hcost using he
  have hg' : planeLegal (↑C : Set (F → K)) g := fun h => planeCandidates_mem.mp (hg h)
  obtain ⟨v, hv, hvCost⟩ := grid_cms_hyperplane hm C hconst hd₀ hd₁ hCcard g hg' f
  exact ⟨v, hv, by simpa only [hcost, planeError] using hvCost⟩

end Papers.LowTotalDegree.Grid
