module

public import Papers.LowTotalDegree.GridCMSBoxPatch
public import Papers.LowTotalDegree.GridCMSCover
import Mathlib.Tactic

/-! Stitch a large independent collection of legal hyperplanes to a global
tensor word. The constant-word hypothesis holds for the Reed–Solomon powers
used in the manuscript. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F K : Type} [DecidableEq D] [Field K]

def boxInPlane (R : D → Set F) (h : GridPlane D F) (i : D) : Set F :=
  R i ∩ (if i = h.1 then {h.2} else Set.univ)

theorem boxCode_global_into (C : Submodule K (F → K)) (R : D → Set F)
    {f : (D → F) → K} (hf : ∀ i x, (fun a => f (update x i a)) ∈ C) :
    boxCode C R f := fun i x _ => ⟨⟨_, hf i x⟩, fun _ _ => rfl⟩

theorem boxCode_local_into (C : Submodule K (F → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    (R : D → Set F) (g : GridPlane D F → (D → F) → K)
    (hg : planeLegal (↑C : Set (F → K)) g) (h : GridPlane D F) :
    boxCode C (boxInPlane R h) (g h) := by
  intro i x hx
  have hxH : x h.1 = h.2 := by simpa [boxInPlane] using (hx h.1).2
  by_cases hi : i = h.1
  · subst i
    refine ⟨⟨fun _ => g h x, hconst _⟩, ?_⟩
    intro a ha
    have he : a = x h.1 := by simpa [boxInPlane, hxH] using ha.2
    simp [he]
  · exact ⟨⟨_, hg h i x hi hxH⟩, fun _ _ => rfl⟩

private theorem boxInPlane_update_same (R : D → Set F) (h : GridPlane D F) (hh : h.2 ∈ R h.1) :
    boxInPlane (update R h.1 Set.univ) h = boxInPlane R h := by
  funext j
  ext a
  by_cases hj : j = h.1
  · subst j
    simp only [boxInPlane, update_self, ite_true, Set.mem_inter_iff, Set.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun he => ⟨he.symm ▸ hh, he⟩, And.right⟩
  · simp [boxInPlane, update_of_ne hj]

private theorem boxInPlane_update_ne (R : D → Set F) (h : GridPlane D F) {i : D}
    (hi : i ≠ h.1) : boxInPlane (update R i Set.univ) h = update (boxInPlane R h) i Set.univ := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [boxInPlane, hi]
  · simp [boxInPlane, update_of_ne hj]

/-- Enlarge an interpolation box while preserving agreement on any
specified hyperplane. -/
theorem cms_expand_equivalence_on_plane (C : Submodule K (F → K))
    (R : D → Set F) (h : GridPlane D F) (i : D)
    (hr : (R i).Nonempty) (hh : h.2 ∈ R h.1)
    (hinj : Function.Injective (codeRestrict C (R i)))
    (f g : (D → F) → K)
    (hf : boxCode C (boxInPlane (update R i Set.univ) h) f)
    (hg : boxCode C (boxInPlane (update R i Set.univ) h) g)
    (he : ∀ x, (∀ j, x j ∈ boxInPlane R h j) → f x = g x) :
    ∀ x, (∀ j, x j ∈ boxInPlane (update R i Set.univ) h j) → f x = g x := by
  by_cases hi : i = h.1
  · subst i
    rw [boxInPlane_update_same R h hh]
    exact he
  · have hiR : boxInPlane R h i = R i := by simp [boxInPlane, hi]
    rw [boxInPlane_update_ne R h hi] at hf hg ⊢
    exact boxCode_unique_expand C (boxInPlane R h) i f g (by simpa only [hiR] using hr)
      (by
        rw [hiR]
        exact hinj) hf hg he

variable [Fintype F]

set_option maxHeartbeats 750000 in
-- Expand the two dense directions, then use uniqueness on each original hyperplane.
open scoped Classical in
theorem cms_interpolate_dense_pair (C : Submodule K (F → K)) (hconst : ∀ a, (fun _ => a) ∈ C)
    (I : Finset (GridPlane D F)) (g : GridPlane D F → (D → F) → K)
    (hI : ∀ h ∈ I, ∀ k ∈ I, ¬ planeConflict g h k)
    (hg : planeLegal (↑C : Set (F → K)) g) {p q : D} (hpq : p ≠ q)
    (hp : (planeFiber I p).Nonempty) (hq : (planeFiber I q).Nonempty)
    (hpi : Function.Injective (codeRestrict C (planeFiber I p : Set F)))
    (hqi : Function.Injective (codeRestrict C (planeFiber I q : Set F))) :
    ∃ f : (D → F) → K, (∀ i x, (fun a => f (update x i a)) ∈ C) ∧
      ∀ h ∈ I, ∀ x, x h.1 = h.2 → f x = g h x := by
  let R := cmsBox I p q
  let R₁ := update R p Set.univ
  let R₂ := update R₁ q Set.univ
  let g₀ := cmsPatch g p
  let g₁ := boxInterpolate C R p g₀
  let g₂ := boxInterpolate C R₁ q g₁
  have hRp : R p = (planeFiber I p : Set F) := by ext a; simp [R, cmsBox, planeFiber]
  have hRq : R q = (planeFiber I q : Set F) := by ext a; simp [R, cmsBox, planeFiber, Ne.symm hpq]
  have hR₁q : R₁ q = (planeFiber I q : Set F) := by simp [R₁, update_of_ne (Ne.symm hpq), hRq]
  have hp' : (R p).Nonempty := by rw [hRp]; exact Finset.coe_nonempty.mpr hp
  have hq' : (R₁ q).Nonempty := by rw [hR₁q]; exact Finset.coe_nonempty.mpr hq
  have hpi' : Function.Injective (codeRestrict C (R p)) := by rw [hRp]; exact hpi
  have hqi' : Function.Injective (codeRestrict C (R₁ q)) := by rw [hR₁q]; exact hqi
  have hR₂ (i : D) : R₂ i = Set.univ := by
    by_cases hi : i = p
    · subst i
      simp [R₂, R₁, update_of_ne hpq]
    · by_cases hj : i = q
      · subst i
        simp [R₂]
      · simp [R₂, R₁, R, cmsBox, hi, hj]
  have hlegal₀ : boxCode C R g₀ := cms_patch_legal C g hg I hpq hI
  have hlegal₁ : boxCode C R₁ g₁ := boxInterpolate_legal C R p g₀ hlegal₀
  have hlegal₂ : boxCode C R₂ g₂ := boxInterpolate_legal C R₁ q g₁ hlegal₁
  have hfull (i : D) (x : D → F) : (fun a => g₂ (update x i a)) ∈ C := by
    obtain ⟨c, hc⟩ := hlegal₂ i x (fun j => by simp only [hR₂, Set.mem_univ])
    have he : (fun a => g₂ (update x i a)) = c.val :=
      funext fun a => hc a (by simp only [hR₂, Set.mem_univ])
    rw [he]
    exact c.property
  refine ⟨g₂, hfull, ?_⟩
  intro h hh x hx
  have hR_h : h.2 ∈ R h.1 := by
    obtain ⟨i, a⟩ := h
    change a ∈ R i
    change (i, a) ∈ I at hh
    by_cases he : i = p
    · subst i
      simpa only [R, cmsBox, ite_true, Set.mem_ofPred_eq] using hh
    · by_cases heq : i = q
      · subst i
        simpa only [R, cmsBox, ite_eq_right he, ite_true, Set.mem_ofPred_eq] using hh
      · simp [R, cmsBox, he, heq]
  have hR₁_h : h.2 ∈ R₁ h.1 := by
    by_cases hh₁ : h.1 = p <;> simp [R₁, hh₁, update_of_ne, hR_h]
  have he₀ (z : D → F) (hz : ∀ j, z j ∈ boxInPlane R h j) : g₂ z = g h z := by
    have hzR (j : D) : z j ∈ R j := (hz j).1
    have hzR₁ (j : D) : z j ∈ R₁ j := by
      by_cases hj : j = p <;> simp [R₁, hj, update_of_ne, hzR]
    have h₁ : g₂ z = g₁ z := boxInterpolate_preserves C R₁ q g₁ hlegal₁
      hqi' z hzR₁
    have h₂ : g₁ z = g₀ z := boxInterpolate_preserves C R p g₀ hlegal₀
      hpi' z hzR
    have h₃ : g₀ z = g h z := cms_patch_matches g I p q hI h hh z hzR
      (by simpa [boxInPlane] using (hz h.1).2)
    exact h₁.trans (h₂.trans h₃)
  have he₁ := cms_expand_equivalence_on_plane C R h p hp'
    hR_h hpi' g₂ (g h)
    (boxCode_global_into C (boxInPlane R₁ h) hfull)
    (boxCode_local_into C hconst R₁ g hg h) he₀
  have he₂ := cms_expand_equivalence_on_plane C R₁ h q hq'
    hR₁_h hqi' g₂ (g h)
    (boxCode_global_into C (boxInPlane R₂ h) hfull)
    (boxCode_local_into C hconst R₂ g hg h) he₁
  refine he₂ x fun j => ?_
  change x j ∈ R₂ j ∩ (if j = h.1 then {h.2} else Set.univ)
  rw [hR₂]
  by_cases hj : j = h.1
  · subst j
    simp [hx]
  · simp [hj]

end Papers.LowTotalDegree.Grid
