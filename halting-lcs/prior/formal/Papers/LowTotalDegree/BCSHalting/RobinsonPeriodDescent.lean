module

public import Papers.LowTotalDegree.BCSHalting.WangPeriodDescent
public import CslibFrontier.Computability.WangTile.Robinson.Hierarchy
import Mathlib.Tactic

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Robinson

open Cslib.WangTile.Robinson

/-- The eastern parity bit of the thin Robinson layer. -/
def eastBit : Thin → Bool
  | .a | .b => false
  | .c | .d => true

theorem eastBit_flip (t : Thin) : eastBit (phaseEast t) = !(eastBit t) := by
  cases t <;> rfl

/-- Concrete recognition by opposite children. The decoder is the short
arithmetic rule in the Apache-2.0 Cslib Frontier Recognizability module. -/
def decodeParent (sw ne : Index) : Index :=
  if ne.val == 4 then sw
  else if h : sw.val < 4 then ⟨sw.val + 4, by omega⟩
  else ⟨sw.val - 24, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Exhaustive kernel reduction checks the 104 concrete child pairs.
theorem decodeParent_children :
    ∀ p : Index, decodeParent (childBlock p 0 0) (childBlock p 1 1) = p := by
  decide +kernel

/-- The unmodified corrected Robinson palette has no horizontal period
on any matching indexed plane. This says nothing about blocked palettes. -/
theorem no_horizontal_period (P : IndexPlane) (n : ℕ) (hn : 0 < n) :
    ¬ Wang.HorizontalPeriod P.index n := by
  let valid := fun f => ∃ Q : IndexPlane, Q.index = f
  let children := fun p : Index => (childBlock p 0 0, childBlock p 1 1)
  have hinj : Function.Injective children := by
    intro a b hab
    have h := congrArg (fun p : Index × Index => decodeParent p.1 p.2) hab
    simpa only [children, decodeParent_children] using h
  refine Wang.no_horizontal_period_of_hierarchy valid (fun a => eastBit (components a).thin)
    ?_ children hinj ?_ P.index ⟨P, rfl⟩ n hn
  · rintro _ ⟨Q, rfl⟩ x y
    rw [thin_east (Q.horizontal x y), eastBit_flip]
  · rintro _ ⟨Q, rfl⟩
    obtain ⟨par⟩ := nonempty_parent Q
    refine ⟨par.coarse.index, par.offsetX.val, par.offsetY.val, ⟨par.coarse, rfl⟩, ?_⟩
    intro x y
    have hsw := par.children x y 0 0
    have hne := par.children x y 1 1
    simp only [children, Fin.val_zero, Nat.cast_zero, add_zero] at hsw ⊢
    rw [hsw, hne]
    rfl

/-- The unmodified scaffold excludes two independent lattice periods. -/
theorem no_independent_periods (P : IndexPlane) (u v : ℤ × ℤ)
    (hu : u ∈ Wang.periodGroup P.index) (hv : v ∈ Wang.periodGroup P.index) :
    u.1 * v.2 - u.2 * v.1 = 0 := by
  by_contra h
  obtain ⟨m, _, hm, _, hperiod, _⟩ := Wang.axis_periods_of_independent P.index u v hu hv h
  exact no_horizontal_period P m hm hperiod

/-- A fixed lookup by the actual tile preserves periods even without
assuming injectivity of the palette enumeration. -/
theorem no_independent_tile_periods (f : ℤ → ℤ → Cslib.WangTile)
    (hf : ∀ x y, f x y ∈ tileSet ∧ (f x y).right = (f (x + 1) y).left ∧
      (f x y).top = (f x (y + 1)).bottom)
    (u v : ℤ × ℤ) (hu : u ∈ Wang.periodGroup f) (hv : v ∈ Wang.periodGroup f) :
    u.1 * v.2 - u.2 * v.1 = 0 := by
  classical
  let lookup (t : Cslib.WangTile) : Index :=
    if h : t ∈ tileSet then Classical.choose (mem_tileSet.mp h) else 0
  have ht (x y : ℤ) : tile (components (lookup (f x y))) = f x y := by
    dsimp only [lookup]
    rw [dite_eq_left (hf x y).1]
    exact Classical.choose_spec (mem_tileSet.mp (hf x y).1)
  let P : IndexPlane := ⟨fun x y => lookup (f x y),
    fun x y => by rw [ht, ht]; exact (hf x y).2.1,
    fun x y => by rw [ht, ht]; exact (hf x y).2.2⟩
  exact no_independent_periods P u v
    (fun x y => congrArg lookup (hu x y)) (fun x y => congrArg lookup (hv x y))

end Papers.LowTotalDegree.BCSHalting.Robinson
