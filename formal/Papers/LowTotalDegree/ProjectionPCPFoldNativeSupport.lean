module

public import Papers.LowTotalDegree.ProjectionPCPFoldNativeRepeated
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! The base table readback can provide ordinary NoDup and membership
facts instead of a dependent enumeration equivalence. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.ProjectionPCPFoldNativeSupport

open ProjectionPCPFoldNativeRows ProjectionPCPFoldNativeRepeated

theorem exists_rowEnumeration {E T : Type} (p : List T) (row : E → T)
    (hrow : Function.Injective row) (hn : p.Nodup)
    (hm : ∀ t, t ∈ p ↔ ∃ e, row e = t) :
    ∃ e : Fin p.length ≃ E, ∀ i, p[i] = row (e i) := by
  classical
  have hx (i : Fin p.length) : ∃ e, row e = p[i] :=
    (hm p[i]).mp (List.getElem_mem i.isLt)
  let pick (i : Fin p.length) := Classical.choose (hx i)
  have hp (i : Fin p.length) : row (pick i) = p[i] := Classical.choose_spec (hx i)
  have hi : Function.Injective pick := by
    intro i j h
    exact hn.injective_get ((hp i).symm.trans ((congrArg row h).trans (hp j)))
  have hs : Function.Surjective pick := by
    intro e
    have hmem : row e ∈ p := (hm (row e)).mpr ⟨e,rfl⟩
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, hrow ((hp ⟨i, hi⟩).trans h)⟩
  exact ⟨Equiv.ofBijective pick ⟨hi,hs⟩, fun i => (hp i).symm⟩

theorem concreteRow_injective {X Y : Type} (wx : X → List Bool) (wy : Y → List Bool)
    (col : X → Y → Column) (n : X → Y → ℕ) (hx : Function.Injective wx)
    (hy : Function.Injective wy) :
    Function.Injective (concreteRow wx wy col n) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [concreteRow, Prod.mk.injEq] at h
  exact Prod.ext (hx h.1) (hy h.2.1)

theorem exists_positiveRowEnumeration {X Y : Type}
    (wx : X → List Bool) (wy : Y → List Bool) (col : X → Y → Column)
    (n : X → Y → ℕ) (hx : Function.Injective wx) (hy : Function.Injective wy)
    (p : List Row) (hn : p.Nodup)
    (hm : ∀ t, t ∈ p ↔ ∃ e : PositiveEdge n, concreteRow wx wy col n e.val = t) :
    ∃ e : Fin p.length ≃ PositiveEdge n, ∀ i, p[i] = concreteRow wx wy col n (e i).val :=
  exists_rowEnumeration p (fun e : PositiveEdge n => concreteRow wx wy col n e.val)
    (fun _ _ h => Subtype.ext (concreteRow_injective wx wy col n hx hy h)) hn hm

end Papers.LowTotalDegree.ProjectionPCPFoldNativeSupport
