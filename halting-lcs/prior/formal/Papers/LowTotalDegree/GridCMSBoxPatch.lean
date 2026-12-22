module

public import Papers.LowTotalDegree.GridCMSConflict
public import Papers.LowTotalDegree.GridRSInterpolate
import Mathlib.Tactic

/-! The common box in CMS's interpolation step is a legal restricted
tensor word, rather than a postulated jointly consistent assignment. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Finset Function
open scoped BigOperators

variable {D F K : Type} [DecidableEq D] [Field K]

/-- The box cut out by the two fibers of a collection of hyperplanes. -/
def cmsBox (I : Finset (GridPlane D F)) (p q : D) (i : D) : Set F :=
  if i = p then {a | (p,a) ∈ I} else if i = q then {a | (q,a) ∈ I} else Set.univ

omit [DecidableEq D] [Field K] in
/-- Independent planes agree wherever a point belongs to both. -/
theorem cms_planes_agree (g : GridPlane D F → (D → F) → K) (I : Finset (GridPlane D F))
    (hI : ∀ h ∈ I, ∀ k ∈ I, ¬ planeConflict g h k)
    {h k : GridPlane D F} (hh : h ∈ I) (hk : k ∈ I) (x : D → F)
    (hxh : x h.1 = h.2) (hxk : x k.1 = k.2) : g h x = g k x := by
  classical
  by_cases hd : h.1 = k.1
  · have he : h.2 = k.2 := hxh.symm.trans ((congrArg x hd).trans hxk)
    rw [Prod.ext hd he]
  · by_contra hn
    exact hI h hh k hk ⟨hd, x, hxh, hxk, hn⟩

/-- The patched table is taken from the first family of planes. -/
def cmsPatch (g : GridPlane D F → (D → F) → K) (p : D) (x : D → F) : K :=
  g (p, x p) x

omit [Field K] in
theorem cms_patch_matches (g : GridPlane D F → (D → F) → K)
    (I : Finset (GridPlane D F)) (p q : D)
    (hI : ∀ h ∈ I, ∀ k ∈ I, ¬ planeConflict g h k)
    (h : GridPlane D F) (hh : h ∈ I) (x : D → F)
    (hx : ∀ i, x i ∈ cmsBox I p q i) (hxH : x h.1 = h.2) :
    cmsPatch g p x = g h x := by
  have hp : (p,x p) ∈ I := by simpa [cmsBox] using hx p
  exact cms_planes_agree g I hI hp hh x rfl hxH

set_option maxHeartbeats 300000 in
-- Use the other family exactly when the first family's defining coordinate varies.
theorem cms_patch_legal (C : Submodule K (F → K))
    (g : GridPlane D F → (D → F) → K) (hg : planeLegal (↑C : Set (F → K)) g)
    (I : Finset (GridPlane D F)) {p q : D} (hpq : p ≠ q)
    (hI : ∀ h ∈ I, ∀ k ∈ I, ¬ planeConflict g h k) :
    boxCode C (cmsBox I p q) (cmsPatch g p) := by
  intro i x hx
  have hR (a : F) (ha : a ∈ cmsBox I p q i) (j : D) :
      update x i a j ∈ cmsBox I p q j := by
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using ha
    · simpa only [update_of_ne hj] using hx j
  by_cases hi : i = p
  · subst i
    have hq : (q,x q) ∈ I := by simpa [cmsBox, Ne.symm hpq] using hx q
    let c : C := ⟨fun a => g (q,x q) (update x p a), hg (q,x q) p x hpq rfl⟩
    refine ⟨c, ?_⟩
    intro a ha
    change cmsPatch g p (update x p a) = g (q,x q) (update x p a)
    exact cms_patch_matches g I p q hI (q,x q) hq _ (hR a ha) (update_of_ne (Ne.symm hpq) ..)
  · let c : C := ⟨fun a => g (p,x p) (update x i a), hg (p,x p) i x hi rfl⟩
    refine ⟨c, ?_⟩
    intro a _
    change g (p, update x i a p) (update x i a) = g (p,x p) (update x i a)
    rw [update_of_ne (Ne.symm hi)]

end Papers.LowTotalDegree.Grid
