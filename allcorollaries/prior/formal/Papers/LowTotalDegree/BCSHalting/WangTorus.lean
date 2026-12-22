module

public import Papers.LowTotalDegree.BCSHalting.WangSyntax
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! The finite rectangle checker must test both wraparound seams for the
periodic problem. The periods are inputs, not inferred from a tileset. -/

@[expose] public section
namespace Papers.LowTotalDegree.BCSHalting.Wang

open WangTile

/-- A finite torus label by an index of the input tileset. -/
abbrev TorusLayout (T : TileSet) (m n : ℕ) := Fin (m + 1) → Fin (n + 1) → Fin T.length

/-- Compatibility including both last-to-first seams. -/
def torusValid (T : TileSet) (m n : ℕ) (f : TorusLayout T m n) : Prop :=
  ∀ x y, HMatches (T.get (f x y)) (T.get (f (x + 1) y)) ∧
    VMatches (T.get (f x y)) (T.get (f x (y + 1)))

instance (T : TileSet) (m n : ℕ) (f : TorusLayout T m n) :
    Decidable (torusValid T m n f) := by
  unfold torusValid
  infer_instance

/-- Exhaustive and executable for fixed positive dimensions m+1,n+1. -/
def torusTileableBool (T : TileSet) (m n : ℕ) : Bool :=
  decide (∃ f : TorusLayout T m n, torusValid T m n f)

theorem torusTileableBool_eq_true (T : TileSet) (m n : ℕ) :
    torusTileableBool T m n = true ↔ ∃ f : TorusLayout T m n, torusValid T m n f := by
  simp only [torusTileableBool, decide_eq_true_eq]

/-- A one-cell open rectangle fits any single tile; a one-cell torus
requires both pairs of its opposite edge colors to agree. -/
theorem single_cell_torus (t : WangTile) :
    torusTileableBool [t] 0 0 = true ↔ t.e = t.w ∧ t.n = t.s := by
  rw [torusTileableBool_eq_true]
  have hget (j : Fin [t].length) : [t].get j = t := by
    have hj : j = 0 := by
      apply Fin.ext
      have hlt : j.val < 1 := j.isLt
      change j.val = 0
      omega
    rw [hj]
    rfl
  constructor
  · rintro ⟨f, hf⟩
    simpa only [hget, HMatches, VMatches] using hf 0 0
  · intro h
    refine ⟨fun _ _ => 0, fun x y => ?_⟩
    simpa only [hget, HMatches, VMatches] using h

end Papers.LowTotalDegree.BCSHalting.Wang
