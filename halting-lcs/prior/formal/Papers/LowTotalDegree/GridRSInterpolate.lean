module

public import Papers.LowTotalDegree.GridRSRestriction
import Mathlib.Tactic

/-! Coordinate interpolation does not change the surrounding restricted
axis codes. This is the linear algebra behind the CMS extension lemma. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {F K D : Type} [Field K] [DecidableEq D]

noncomputable def boxInterpolate (C : Submodule K (F → K)) (R : D → Set F)
    (i : D) (g : (D → F) → K) (x : D → F) : K :=
  ((codeRestrict C (R i)).leftInverse (fun a => g (update x i a.val))).val (x i)

theorem boxInterpolate_preserves (C : Submodule K (F → K)) (R : D → Set F)
    (i : D) (g : (D → F) → K) (hg : boxCode C R g)
    (hinj : Function.Injective (codeRestrict C (R i))) (x : D → F)
    (hx : ∀ k, x k ∈ R k) : boxInterpolate C R i g x = g x := by
  obtain ⟨c, hc⟩ := hg i x hx
  have hr : (fun a : R i => g (update x i a.val)) = codeRestrict C (R i) c :=
    funext fun a => hc a.val a.property
  simp only [boxInterpolate, hr, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj)]
  rw [← hc (x i) (hx i), Function.update_eq_self]

omit [DecidableEq D] in
open scoped Classical in
private theorem box_interp_apply_cols {J : Type} [Fintype J] [DecidableEq J]
    {C : Submodule K (F → K)} (L : (J → K) →ₗ[K] C) (v : J → K) (a : F) :
    (L v).val a = ∑ s, v s * (L (Pi.single s 1)).val a := by
  have hv : v = ∑ s, v s • Pi.single s (1 : K) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    · simp
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

set_option maxHeartbeats 400000 in
-- Compare the other restricted axes with a linear combination of their old witnesses.
open scoped Classical in
theorem boxInterpolate_legal [Finite F] (C : Submodule K (F → K)) (R : D → Set F)
    (i : D) (g : (D → F) → K) (hg : boxCode C R g) :
    boxCode C (update R i Set.univ) (boxInterpolate C R i g) := by
  let : Fintype F := Fintype.ofFinite F
  intro k x hx
  let L := (codeRestrict C (R i)).leftInverse
  by_cases hk : k = i
  · subst k
    refine ⟨L (fun a => g (update x i a.val)), ?_⟩
    intro a _
    simp only [boxInterpolate, update_idem, update_self, L]
  · have hj (s : R i) (j : D) : update x i s.val j ∈ R j := by
      by_cases hj : j = i
      · subst j
        exact (by simpa only [update_self] using s.property)
      · simpa only [update_of_ne hj] using hx j
    choose c hc using (fun s : R i => hg k (update x i s.val) (hj s))
    let c' := ∑ s : R i, (L (Pi.single s 1)).val (x i) • c s
    refine ⟨c', ?_⟩
    intro a ha
    have ha' : a ∈ R k := by simpa only [update_of_ne hk] using ha
    change
      (L (fun s => g (update (update x k a) i s.val))).val (update x k a i) =
        c'.val a
    rw [update_of_ne (Ne.symm hk), box_interp_apply_cols]
    simp only [c', Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [update_comm hk, hc s a ha', mul_comm]

end Papers.LowTotalDegree.Grid
