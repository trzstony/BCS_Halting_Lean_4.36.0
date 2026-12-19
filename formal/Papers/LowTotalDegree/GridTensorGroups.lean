module

public import Papers.LowTotalDegree.GridGeometry
public import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic

/-! Grouping the directions of a tensor code into equally-sized blocks
does not change which tables are codewords. -/

@[expose] public section

namespace Papers.LowTotalDegree.Grid

open Function

variable {F K D G H : Type} [Field K] [DecidableEq D] [DecidableEq G] [DecidableEq H]

/-- Legal axis-parallel words form a linear subspace on the tensor grid. -/
def tensorGridSubmodule (C : Submodule K (F → K)) (D : Type) [DecidableEq D] :
    Submodule K ((D → F) → K) where
  carrier := {f | ∀ i x, (fun a => f (update x i a)) ∈ C}
  zero_mem' _ _ := C.zero_mem
  add_mem' hf hg i x := C.add_mem (hf i x) (hg i x)
  smul_mem' a _ hf i x := C.smul_mem a (hf i x)

theorem tensorGridSubmodule_mem (C : Submodule K (F → K)) (f : (D → F) → K) :
    f ∈ tensorGridSubmodule C D ↔ ∀ i x, (fun a => f (update x i a)) ∈ C := Iff.rfl

theorem tensorGridSubmodule_const (C : Submodule K (F → K)) (hc : ∀ a, (fun _ => a) ∈ C) (c : K) :
    (fun _ : D → F => c) ∈ tensorGridSubmodule C D := fun _ _ => hc c

theorem tensorGridSubmodule_fin (C : Submodule K (F → K)) {m : ℕ} (f : Point m F → K) :
    f ∈ tensorGridSubmodule C (Fin m) ↔ IsTensorWord (↑C : Set (F → K)) f := Iff.rfl

/-- Index a tuple of blocks either by a pair or by a nested function. -/
def gridFlatten (x : G → H → F) : (G × H) → F :=
  fun p => x p.1 p.2

def gridBlockEquiv : ((G × H) → F) ≃ (G → (H → F)) where
  toFun x g h := x (g,h)
  invFun := gridFlatten
  left_inv _ := by funext p; cases p; rfl
  right_inv _ := rfl

theorem gridFlatten_update_pair (x : G → H → F) (i : G) (j : H) (a : F) :
    gridFlatten (update x i (update (x i) j a)) =
      update (gridFlatten x) (i,j) a := by
  funext ⟨g,h⟩
  by_cases hg : g = i
  · subst g
    by_cases hh : h = j
    · subst h
      simp [gridFlatten]
    · have hn : (i,h) ≠ (i,j) := fun h => hh (congrArg Prod.snd h)
      simp [gridFlatten, update_of_ne hh, update_of_ne hn]
  · have hn : (g,h) ≠ (i,j) := fun h => hg (congrArg Prod.fst h)
    simp [gridFlatten, update_of_ne hg, update_of_ne hn]

theorem tensorGridSubmodule_group (C : Submodule K (F → K)) (f : ((G × H) → F) → K) :
    f ∈ tensorGridSubmodule C (G × H) ↔
      (fun x : G → H → F => f (gridFlatten x)) ∈
        tensorGridSubmodule (tensorGridSubmodule C H) G := by
  simp only [tensorGridSubmodule_mem]
  constructor
  · intro hf i x j z
    have h := hf (i,j) (gridFlatten (update x i z))
    have hx (a : F) :
        gridFlatten (update x i (update z j a)) =
          update (gridFlatten (update x i z)) (i,j) a := by
      rw [← gridFlatten_update_pair, update_self, update_idem]
    simpa only [hx] using h
  · intro hf p x
    obtain ⟨i,j⟩ := p
    let y := gridBlockEquiv x
    have h := hf i y j (y i)
    have hx (a : F) :
        gridFlatten (update y i (update (y i) j a)) = update x (i,j) a := by
      rw [gridFlatten_update_pair]
      rfl
    simpa only [hx] using h

end Papers.LowTotalDegree.Grid
