module

public import Papers.LowTotalDegree.BCSHalting.PeriodicWang
import Mathlib.Tactic

@[expose] public section
set_option linter.style.whitespace false
namespace Papers.LowTotalDegree.BCSHalting.WangPatchCompiler

/-- Two consecutive rows of three cells, read from west to east. -/
abbrev Patch (k : ℕ) := (Fin k × Fin k × Fin k) × (Fin k × Fin k × Fin k)

def patchAt {k : ℕ} (f : ℤ → ℤ → Fin k) (x y : ℤ) : Patch k :=
  ((f x y, f (x+1) y, f (x+2) y), (f x (y+1), f (x+1) (y+1), f (x+2) (y+1)))

def left {k : ℕ} (p : Patch k) : (Fin k × Fin k) × (Fin k × Fin k) :=
  ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1))

def right {k : ℕ} (p : Patch k) : (Fin k × Fin k) × (Fin k × Fin k) :=
  (p.1.2, p.2.2)

def tile {k : ℕ} (p : Patch k) : Wang.WangTile :=
  ⟨Encodable.encode p.2, Encodable.encode p.1, Encodable.encode (right p),
    Encodable.encode (left p)⟩

theorem horizontal_iff {k : ℕ} (p q : Patch k) :
    (tile p).HMatches (tile q) ↔ right p = left q :=
  ⟨fun h => Encodable.encode_injective h, fun h => congrArg Encodable.encode h⟩

theorem vertical_iff {k : ℕ} (p q : Patch k) :
    (tile p).VMatches (tile q) ↔ p.2 = q.1 :=
  ⟨fun h => Encodable.encode_injective h, fun h => congrArg Encodable.encode h⟩

/-- The south and north colors together already encode all six cells. -/
theorem tile_injective (k : ℕ) : Function.Injective (@tile k) := by
  intro p q h
  apply Prod.ext
  · exact Encodable.encode_injective (congrArg Wang.WangTile.s h)
  · exact Encodable.encode_injective (congrArg Wang.WangTile.n h)

theorem patch_horizontal {k : ℕ} (f : ℤ → ℤ → Fin k) (x y : ℤ) :
    right (patchAt f x y) = left (patchAt f (x+1) y) := by
  unfold right left patchAt
  rw [show x + 1 + 1 = x + 2 by omega]

theorem patch_vertical {k : ℕ} (f : ℤ → ℤ → Fin k) (x y : ℤ) :
    (patchAt f x y).2 = (patchAt f x (y+1)).1 := rfl

/-- Overlap forces the full patch to be determined by the lower-left cell
of this patch and the neighboring ones. -/
theorem recover_patch {k : ℕ} (P : ℤ → ℤ → Patch k)
    (hh : ∀ x y, right (P x y) = left (P (x+1) y))
    (hv : ∀ x y, (P x y).2 = (P x (y+1)).1) (x y : ℤ) :
    patchAt (fun x y => (P x y).1.1) x y = P x y := by
  have row (y : ℤ) :
      ((P x y).1.1, (P (x+1) y).1.1, (P (x+2) y).1.1) = (P x y).1 := by
    have h₁ := congrArg (fun p => p.1.1) (hh x y)
    have h₂ := congrArg (fun p => p.1.2) (hh x y)
    have h₃ := congrArg (fun p => p.1.1) (hh (x+1) y)
    change (P x y).1.2.1 = (P (x+1) y).1.1 at h₁
    change (P x y).1.2.2 = (P (x+1) y).1.2.1 at h₂
    change (P (x+1) y).1.2.1 = (P (x+1+1) y).1.1 at h₃
    rw [show x + 1 + 1 = x + 2 by omega] at h₃
    rw [← h₁, ← h₃, ← h₂]
  unfold patchAt
  rw [row y, row (y+1), ← hv x y]

/-- Decoding and recording are inverse on planes satisfying the overlaps.
This is stronger than the existential periodic-tiling equivalence. -/
def Overlap (k : ℕ) (P : ℤ → ℤ → Patch k) : Prop :=
  (∀ x y, right (P x y) = left (P (x+1) y)) ∧
  (∀ x y, (P x y).2 = (P x (y+1)).1)

def windowEquiv (k : ℕ) : (ℤ → ℤ → Fin k) ≃ {P : ℤ → ℤ → Patch k // Overlap k P} where
  toFun f := ⟨patchAt f, patch_horizontal f, patch_vertical f⟩
  invFun P := fun x y => (P.val x y).1.1
  left_inv _ := rfl
  right_inv P := Subtype.ext (funext fun x => funext fun y =>
    recover_patch P.val P.property.1 P.property.2 x y)

theorem translation (k : ℕ) (f : ℤ → ℤ → Fin k) (a b x y : ℤ) :
    patchAt (fun i j => f (i+a) (j+b)) x y = patchAt f (x+a) (y+b) := by
  simp only [patchAt, add_right_comm]

def product {A B : Type} (as : List A) (bs : List B) : List (A × B) :=
  as.flatMap fun a => bs.map fun b => (a,b)

private theorem mem_product {A B : Type} {as : List A} {bs : List B} (a : A) (b : B)
    (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ product as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

def allPatches (k : ℕ) : List (Patch k) :=
  let a := List.finRange k
  let row := product a (product a a)
  product row row

theorem mem_allPatches {k : ℕ} (p : Patch k) : p ∈ allPatches k := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ := p
  refine mem_product _ _ (mem_product a _ ?_ (mem_product b c ?_ ?_))
    (mem_product d _ ?_ (mem_product e f ?_ ?_)) <;> exact List.mem_finRange _

def allowed {k : ℕ} (ok : Patch k → Bool) : List (Patch k) :=
  (allPatches k).filter ok

/-- Compile a finite, executable local predicate into ordinary Wang edges. -/
def compile {k : ℕ} (ok : Patch k → Bool) : Wang.TileSet :=
  (allowed ok).map tile

def HasPeriodicPatches {k : ℕ} (ok : Patch k → Bool) : Prop :=
  ∃ (f : ℤ → ℤ → Fin k) (m n : ℕ), 0 < m ∧ 0 < n ∧
    (∀ x y, f (x+m) y = f x y) ∧ (∀ x y, f x (y+n) = f x y) ∧
    ∀ x y, ok (patchAt f x y) = true

theorem compile_correct {k : ℕ} (ok : Patch k → Bool) :
    Wang.HasDoublyPeriodicTiling (compile ok) ↔ HasPeriodicPatches ok := by
  classical
  rw [Wang.doubly_periodic_iff_finite_torus, ← Wang.axis_periodic_iff_finite_torus]
  constructor
  · rintro ⟨f,m,n,hm,hn,hh,hv,hmp,hnp⟩
    have hex (i : Fin (compile ok).length) :
        ∃ p, p ∈ allowed ok ∧ tile p = (compile ok).get i :=
      List.mem_map.mp (List.get_mem _ i)
    let lookup (i : Fin (compile ok).length) := Classical.choose (hex i)
    have ht (i) : tile (lookup i) = (compile ok).get i := (Classical.choose_spec (hex i)).2
    have hvalid (i) : ok (lookup i) = true :=
      (List.mem_filter.mp (Classical.choose_spec (hex i)).1).2
    let P (x y : ℤ) := lookup (f x y)
    have hPh (x y) : right (P x y) = left (P (x+1) y) := by
      apply (horizontal_iff _ _).1
      change (tile (lookup (f x y))).HMatches (tile (lookup (f (x+1) y)))
      rw [ht, ht]
      exact hh x y
    have hPv (x y) : (P x y).2 = (P x (y+1)).1 := by
      apply (vertical_iff _ _).1
      change (tile (lookup (f x y))).VMatches (tile (lookup (f x (y+1))))
      rw [ht, ht]
      exact hv x y
    refine ⟨fun x y => (P x y).1.1,m,n,hm,hn,?_,?_,?_⟩
    · intro x y
      exact congrArg (fun i => (lookup i).1.1) (hmp x y)
    · intro x y
      exact congrArg (fun i => (lookup i).1.1) (hnp x y)
    · intro x y
      rw [recover_patch P hPh hPv]
      exact hvalid (f x y)
  · rintro ⟨f,m,n,hm,hn,hmp,hnp,hvalid⟩
    have hex (p : Patch k) (h : ok p = true) :
        ∃ j : Fin (compile ok).length, (compile ok).get j = tile p := by
      apply List.mem_iff_get.mp
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem_allPatches p,h⟩,rfl⟩
    let lookup (p : {p : Patch k // ok p = true}) := Classical.choose (hex p.val p.property)
    let F (x y : ℤ) := lookup ⟨patchAt f x y, hvalid x y⟩
    have ht (x y : ℤ) : (compile ok).get (F x y) = tile (patchAt f x y) :=
      Classical.choose_spec (hex _ (hvalid x y))
    refine ⟨F,m,n,hm,hn,?_,?_,?_,?_⟩
    · intro x y
      rw [ht, ht]
      exact (horizontal_iff _ _).2 (patch_horizontal f x y)
    · intro x y
      rw [ht, ht]
      exact (vertical_iff _ _).2 (patch_vertical f x y)
    · intro x y
      apply congrArg lookup
      apply Subtype.ext
      change patchAt f (x+m) y = patchAt f x y
      simp only [patchAt, show x + m + 1 = x + 1 + m by omega,
        show x + m + 2 = x + 2 + m by omega, hmp]
    · intro x y
      apply congrArg lookup
      apply Subtype.ext
      change patchAt f x (y+n) = patchAt f x y
      simp only [patchAt, show y + n + 1 = y + 1 + n by omega, hnp]

end Papers.LowTotalDegree.BCSHalting.WangPatchCompiler
