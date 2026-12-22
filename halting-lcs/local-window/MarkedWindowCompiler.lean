import DesignatedCorner
import Papers.LowTotalDegree.BCSHalting.WangPatchCompiler
import Mathlib.Tactic

/-! An executable fixed-window overlap compiler which preserves the mark at
the actual center. Polynomial candidate/table cardinalities are explicit.
No soundness assertion about an arbitrary local predicate is assumed. -/

namespace HaltingLCS.MarkedWindowCompiler

open Papers.LowTotalDegree.BCSHalting
open HaltingLCS.DesignatedCorner

/-- The center is the middle cell of the lower row, not the patch anchor. -/
def center {k : ℕ} (p : WangPatchCompiler.Patch k) : Fin k := p.1.2.1

/-- The six positions used by the tableau rules; the anchor is one step west. -/
def windowAt {k : ℕ} (s : ℤ → ℤ → Fin k) (x y : ℤ) : WangPatchCompiler.Patch k :=
  WangPatchCompiler.patchAt s (x - 1) y

@[simp]
theorem center_windowAt {k : ℕ} (s : ℤ → ℤ → Fin k) (x y : ℤ) :
    center (windowAt s x y) = s x y := by
  simp only [center, windowAt, WangPatchCompiler.patchAt, sub_add_cancel]

theorem window_horizontal {k : ℕ} (s : ℤ → ℤ → Fin k) (x y : ℤ) :
    WangPatchCompiler.right (windowAt s x y) = WangPatchCompiler.left (windowAt s (x + 1) y) := by
  simpa only [windowAt, add_sub_cancel_right, sub_add_cancel] using
    WangPatchCompiler.patch_horizontal s (x - 1) y

theorem window_vertical {k : ℕ} (s : ℤ → ℤ → Fin k) (x y : ℤ) :
    (windowAt s x y).2 = (windowAt s x (y + 1)).1 :=
  WangPatchCompiler.patch_vertical s (x - 1) y

theorem recover_centered_window {k : ℕ} (p : ℤ → ℤ → WangPatchCompiler.Patch k)
    (hh : ∀ x y, WangPatchCompiler.right (p x y) = WangPatchCompiler.left (p (x + 1) y))
    (hv : ∀ x y, (p x y).2 = (p x (y + 1)).1) (x y : ℤ) :
    windowAt (fun a b => center (p a b)) x y = p x y := by
  have he (a b : ℤ) : center (p a b) = (p (a + 1) b).1.1 :=
    congrArg (fun q => q.1.1) (hh a b)
  unfold windowAt
  simp only [WangPatchCompiler.patchAt, he, sub_add_cancel,
    show x - 1 + 2 + 1 = x + 2 by omega]
  simpa only [WangPatchCompiler.patchAt, sub_add_cancel] using WangPatchCompiler.recover_patch p hh hv x y

theorem window_period_x {k m : ℕ} {s : ℤ → ℤ → Fin k}
    (h : ∀ x y, s (x + m) y = s x y) (x y : ℤ) :
    windowAt s (x + m) y = windowAt s x y := by
  simp only [windowAt, WangPatchCompiler.patchAt,
    show x + (m : ℤ) - 1 = (x - 1) + m by omega,
    show (x - 1) + (m : ℤ) + 1 = (x - 1 + 1) + m by omega,
    show (x - 1) + (m : ℤ) + 2 = (x - 1 + 2) + m by omega, h]

theorem window_period_y {k n : ℕ} {s : ℤ → ℤ → Fin k}
    (h : ∀ x y, s x (y + n) = s x y) (x y : ℤ) :
    windowAt s x (y + n) = windowAt s x y := by
  simp only [windowAt, WangPatchCompiler.patchAt,
    show y + (n : ℤ) + 1 = (y + 1) + n by omega, h]

def compiledPatch {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (i : Fin (WangPatchCompiler.compile ok).length) :
    WangPatchCompiler.Patch k :=
  (WangPatchCompiler.allowed ok).get (i.cast (by simp only [WangPatchCompiler.compile, List.length_map]))

theorem compiled_get {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (i : Fin (WangPatchCompiler.compile ok).length) :
    (WangPatchCompiler.compile ok).get i = WangPatchCompiler.tile (compiledPatch ok i) := by
  have hi : i.val < (WangPatchCompiler.allowed ok).length := by
    simpa only [WangPatchCompiler.compile, List.length_map] using i.isLt
  change ((WangPatchCompiler.allowed ok).map WangPatchCompiler.tile)[i.val]'i.isLt =
    WangPatchCompiler.tile ((WangPatchCompiler.allowed ok)[i.val]'hi)
  exact List.getElem_map _

theorem compiled_valid {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (i : Fin (WangPatchCompiler.compile ok).length) :
    ok (compiledPatch ok i) = true :=
  (List.mem_filter.mp (List.get_mem _ _)).2

theorem compiled_surjective {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (p : WangPatchCompiler.Patch k)
    (hp : ok p = true) : ∃ i : Fin (WangPatchCompiler.compile ok).length, compiledPatch ok i = p := by
  have ht : WangPatchCompiler.tile p ∈ WangPatchCompiler.compile ok :=
    List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨WangPatchCompiler.mem_allPatches p, hp⟩, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
  exact ⟨i, WangPatchCompiler.tile_injective k ((compiled_get ok i).symm.trans hi)⟩

/-- The designated set is computed from the middle label of each allowed window. -/
def designated {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (marked : Fin k → Bool) :
    Finset (Fin (WangPatchCompiler.compile ok).length) :=
  Finset.univ.filter fun i => marked (center (compiledPatch ok i)) = true

@[simp]
theorem mem_designated {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (marked : Fin k → Bool)
    (i : Fin (WangPatchCompiler.compile ok).length) :
    i ∈ designated ok marked ↔ marked (center (compiledPatch ok i)) = true := by
  simp only [designated, Finset.mem_filter, Finset.mem_univ, true_and]

def MarkedLocalPlane {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (marked : Fin k → Bool) : Prop :=
  ∃ (s : ℤ → ℤ → Fin k) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, s (x + m) y = s x y) ∧
    (∀ x y, s x (y + n) = s x y) ∧
    (∀ x y, ok (windowAt s x y) = true) ∧ marked (s 0 0) = true

/-- Exact marked overlap compiler, in the designated tiling convention of §4.1. -/
theorem compile_marked_correct {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (marked : Fin k → Bool) :
    HasDesignatedPeriodicTiling (WangPatchCompiler.compile ok) (designated ok marked) ↔
      MarkedLocalPlane ok marked := by
  rw [independent_iff_axis_marked]
  constructor
  · rintro ⟨f, m, n, hm, hn, hh, hv, hpx, hpy, hmark⟩
    let p (x y : ℤ) := compiledPatch ok (f x y)
    let s (x y : ℤ) := center (p x y)
    have hph (x y : ℤ) : WangPatchCompiler.right (p x y) = WangPatchCompiler.left (p (x + 1) y) := by
      apply (WangPatchCompiler.horizontal_iff _ _).1
      change (WangPatchCompiler.tile (compiledPatch ok (f x y))).HMatches
        (WangPatchCompiler.tile (compiledPatch ok (f (x + 1) y)))
      rw [← compiled_get, ← compiled_get]
      exact hh x y
    have hpv (x y : ℤ) : (p x y).2 = (p x (y + 1)).1 := by
      apply (WangPatchCompiler.vertical_iff _ _).1
      change (WangPatchCompiler.tile (compiledPatch ok (f x y))).VMatches
        (WangPatchCompiler.tile (compiledPatch ok (f x (y + 1))))
      rw [← compiled_get, ← compiled_get]
      exact hv x y
    refine ⟨s, m, n, hm, hn, ?_, ?_, ?_, (mem_designated _ _ _).mp hmark⟩
    · intro x y
      exact congrArg (fun i => center (compiledPatch ok i)) (hpx x y)
    · intro x y
      exact congrArg (fun i => center (compiledPatch ok i)) (hpy x y)
    · intro x y
      change ok (windowAt (fun a b => center (p a b)) x y) = true
      rw [recover_centered_window p hph hpv]
      exact compiled_valid ok (f x y)
  · rintro ⟨s, m, n, hm, hn, hpx, hpy, hvalid, hmark⟩
    let lookup (a : {p : WangPatchCompiler.Patch k // ok p = true}) :=
      Classical.choose (compiled_surjective ok a.val a.property)
    let f (x y : ℤ) := lookup ⟨windowAt s x y, hvalid x y⟩
    have hf (x y : ℤ) : compiledPatch ok (f x y) = windowAt s x y :=
      Classical.choose_spec (compiled_surjective ok _ (hvalid x y))
    refine ⟨f, m, n, hm, hn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      change ((WangPatchCompiler.compile ok).get (f x y)).HMatches ((WangPatchCompiler.compile ok).get (f (x + 1) y))
      rw [compiled_get, compiled_get, hf, hf]
      exact (WangPatchCompiler.horizontal_iff _ _).2 (window_horizontal s x y)
    · intro x y
      change ((WangPatchCompiler.compile ok).get (f x y)).VMatches ((WangPatchCompiler.compile ok).get (f x (y + 1)))
      rw [compiled_get, compiled_get, hf, hf]
      exact (WangPatchCompiler.vertical_iff _ _).2 (window_vertical s x y)
    · intro x y
      apply congrArg lookup
      exact Subtype.ext (window_period_x hpx x y)
    · intro x y
      apply congrArg lookup
      exact Subtype.ext (window_period_y hpy x y)
    · rw [mem_designated, hf, center_windowAt]
      exact hmark

private theorem product_length {A B : Type} (xs : List A) (ys : List B) :
    (WangPatchCompiler.product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [WangPatchCompiler.product]
  | cons x xs ih =>
    change ((ys.map fun b => (x,b)) ++ WangPatchCompiler.product xs ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]

theorem all_candidates_length (k : ℕ) : (WangPatchCompiler.allPatches k).length = k ^ 6 := by
  simp only [WangPatchCompiler.allPatches, product_length, List.length_finRange]
  ring

theorem compiled_tile_count {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) :
    (WangPatchCompiler.compile ok).length ≤ k ^ 6 := by
  rw [WangPatchCompiler.compile, List.length_map, ← all_candidates_length]
  exact List.length_filter_le _ _

/-- Generic executable enumeration of forbidden ordered pairs in one direction. -/
def forbiddenPairs (T : Wang.TileSet) (vertical : Bool) :
    List (Fin T.length × Fin T.length) :=
  (WangPatchCompiler.product (List.finRange T.length) (List.finRange T.length)).filter fun (i, j) =>
    if vertical then decide (¬ VMatch T i j) else decide (¬ HMatch T i j)

theorem mem_forbiddenPairs (T : Wang.TileSet) (vertical : Bool) (i j : Fin T.length) :
    (i,j) ∈ forbiddenPairs T vertical ↔
      if vertical then ¬ VMatch T i j else ¬ HMatch T i j := by
  have hmem : (i,j) ∈ WangPatchCompiler.product (List.finRange T.length) (List.finRange T.length) := by
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩
  cases vertical <;> simp [forbiddenPairs, hmem]

theorem compiled_forbidden_count {k : ℕ} (ok : WangPatchCompiler.Patch k → Bool) (vertical : Bool) :
    (forbiddenPairs (WangPatchCompiler.compile ok) vertical).length ≤ k ^ 12 := by
  calc
    _ ≤ (WangPatchCompiler.product (List.finRange (WangPatchCompiler.compile ok).length)
        (List.finRange (WangPatchCompiler.compile ok).length)).length := List.length_filter_le _ _
    _ = (WangPatchCompiler.compile ok).length * (WangPatchCompiler.compile ok).length := by
      rw [product_length, List.length_finRange]
    _ ≤ k ^ 6 * k ^ 6 := Nat.mul_le_mul (compiled_tile_count ok) (compiled_tile_count ok)
    _ = k ^ 12 := (pow_add k 6 6).symm

end HaltingLCS.MarkedWindowCompiler

#print axioms HaltingLCS.MarkedWindowCompiler.recover_centered_window
#print axioms HaltingLCS.MarkedWindowCompiler.compile_marked_correct
#print axioms HaltingLCS.MarkedWindowCompiler.all_candidates_length
#print axioms HaltingLCS.MarkedWindowCompiler.compiled_tile_count
#print axioms HaltingLCS.MarkedWindowCompiler.mem_forbiddenPairs
#print axioms HaltingLCS.MarkedWindowCompiler.compiled_forbidden_count
