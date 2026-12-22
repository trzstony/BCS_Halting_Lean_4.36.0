module

public import Papers.LowTotalDegree.BCSHalting.JointCoordinateBasis
public import Papers.LowTotalDegree.BCSHalting.ElementaryTupleFixedGeometry
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-! A common adapted basis over F₂ produces one actual invertible
binary matrix transporting the three coordinate spans simultaneously. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.BinaryAdaptedCoordinates

open Matrix JointCoordinateBasis
open scoped MatrixGroups BigOperators

variable {I : Type}

abbrev Columns := I → ZMod 2

/-- Coordinates supported in a fixed reference set. -/
def coordinateSpan (S : Set I) : Submodule (ZMod 2) (Columns (I := I)) where
  carrier := {v | ∀ i ∉ S, v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {u v} hu hv := fun i hi => by
    change u i + v i = 0
    rw [hu i hi, hv i hi, add_zero]
  smul_mem' c v hv := fun i hi => by change c • v i = 0; rw [hv i hi, smul_zero]

section CoordinateBasis
variable [Finite I] [DecidableEq I]

theorem coordinateSpan_basis (S : Set I) :
    coordinateSpan S =
      Submodule.span (ZMod 2) (Set.range fun i : S => (Pi.single i.val 1 : Columns (I := I))) := by
  classical
  let _ := Fintype.ofFinite I
  apply le_antisymm
  · intro v hv
    have he : (∑ i, v i • (Pi.single i 1 : Columns (I := I))) = v := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun (ZMod 2) I).sum_repr v
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [show v i = 0 from hv i hi, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩ i hi
    have hne : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
    simp [hne]

theorem map_coordinateSpan_range {K : Type} (f : K → I)
    (L : Columns (I := I) →ₗ[ZMod 2] Columns (I := I)) :
    (coordinateSpan (Set.range f)).map L =
      Submodule.span (ZMod 2) (Set.range fun k => L (Pi.single (f k) 1)) := by
  rw [coordinateSpan_basis, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨⟨i, ⟨k, rfl⟩⟩, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨⟨f k, k, rfl⟩, rfl⟩, rfl⟩

end CoordinateBasis

variable [Fintype I] {U W : Submodule (ZMod 2) (Columns (I := I))}

abbrev Index (b : JointBasis U W) := ((Fin b.common ⊕ Fin b.left) ⊕ Fin b.right) ⊕ b.extra

def label (b : JointBasis U W) : Index b ≃ I := b.basis.indexEquiv (Pi.basisFun (ZMod 2) I)

def adaptedEquiv (b : JointBasis U W) : Columns (I := I) ≃ₗ[ZMod 2] Columns (I := I) :=
  (Pi.basisFun (ZMod 2) I).equiv b.basis (label b).symm

section AdaptedUnit
variable [DecidableEq I]

theorem adaptedEquiv_apply (b : JointBasis U W) (i : Index b) :
    adaptedEquiv b (Pi.single (label b i) 1) = b.basis i := by
  rw [← Pi.basisFun_apply, adaptedEquiv, Module.Basis.equiv_apply, Equiv.symm_apply_apply]

def adaptedUnit (b : JointBasis U W) : (Matrix I I (ZMod 2))ˣ :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (adaptedEquiv b))

theorem adaptedUnit_apply (b : JointBasis U W) (v : Columns (I := I)) :
    (adaptedUnit b).val *ᵥ v = adaptedEquiv b v := by
  have he : Matrix.GeneralLinearGroup.toLin (adaptedUnit b) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (adaptedEquiv b) :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
  have hv := congrArg (fun g : LinearMap.GeneralLinearGroup (ZMod 2) (Columns (I := I)) =>
    (g : Columns (I := I) →ₗ[ZMod 2] Columns (I := I)) v) he
  simpa only [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecLin_apply,
    LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.coe_coe] using hv

end AdaptedUnit

def commonIndex (b : JointBasis U W) (i : Fin b.common) : I :=
  label b (Sum.inl (Sum.inl (Sum.inl i)))

def leftIndex (b : JointBasis U W) (i : Fin b.left) : I :=
  label b (Sum.inl (Sum.inl (Sum.inr i)))

def rightIndex (b : JointBasis U W) (i : Fin b.right) : I :=
  label b (Sum.inl (Sum.inr i))

def commonSet (b : JointBasis U W) : Set I := Set.range (commonIndex b)

def leftSet (b : JointBasis U W) : Set I := commonSet b ∪ Set.range (leftIndex b)

def rightSet (b : JointBasis U W) : Set I := commonSet b ∪ Set.range (rightIndex b)

theorem commonIndex_injective (b : JointBasis U W) : Function.Injective (commonIndex b) := by
  intro i j hij
  have h := (label b).injective hij
  exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))

theorem leftIndex_injective (b : JointBasis U W) : Function.Injective (leftIndex b) := by
  intro i j hij
  have h := (label b).injective hij
  exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))

theorem rightIndex_injective (b : JointBasis U W) : Function.Injective (rightIndex b) := by
  intro i j hij
  have h := (label b).injective hij
  exact Sum.inr.inj (Sum.inl.inj h)

theorem left_outside_common (b : JointBasis U W) (i : Fin b.left) :
    leftIndex b i ∉ commonSet b := by
  rintro ⟨j, h⟩
  have hh := (label b).injective h
  cases hh

theorem right_outside_common (b : JointBasis U W) (i : Fin b.right) :
    rightIndex b i ∉ commonSet b := by
  rintro ⟨j, h⟩
  have hh := (label b).injective h
  cases hh

def leftTuple (b : JointBasis U W) :
    Fin b.left ↪ ElementaryTupleFixedGeometry.Complement (commonSet b) :=
  ⟨fun i => ⟨leftIndex b i, left_outside_common b i⟩,
    fun _ _ h => leftIndex_injective b (congrArg Subtype.val h)⟩

def rightTuple (b : JointBasis U W) :
    Fin b.right ↪ ElementaryTupleFixedGeometry.Complement (commonSet b) :=
  ⟨fun i => ⟨rightIndex b i, right_outside_common b i⟩,
    fun _ _ h => rightIndex_injective b (congrArg Subtype.val h)⟩

theorem tuples_disjoint (b : JointBasis U W) :
    ¬ FixedSpanAngleAveraging.overlap (leftTuple b) (rightTuple b) := by
  rintro ⟨i, j, h⟩
  have hh := (label b).injective (congrArg Subtype.val h)
  cases hh

theorem image_common (b : JointBasis U W) :
    (coordinateSpan (commonSet b)).map (adaptedEquiv b).toLinearMap = U ⊓ W := by
  classical
  rw [commonSet, map_coordinateSpan_range]
  simpa only [commonIndex, LinearEquiv.coe_coe, adaptedEquiv_apply] using b.common_span

theorem image_left (b : JointBasis U W) :
    (coordinateSpan (leftSet b)).map (adaptedEquiv b).toLinearMap = U := by
  classical
  have he : leftSet b = Set.range (Sum.elim (commonIndex b) (leftIndex b)) := by
    ext i
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
    · rintro ⟨a | a, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
  rw [he, map_coordinateSpan_range]
  have hv (i : Fin b.common ⊕ Fin b.left) :
      adaptedEquiv b (Pi.single ((Sum.elim (commonIndex b) (leftIndex b)) i) 1) =
        b.basis (Sum.inl (Sum.inl i)) := by
    rcases i with a | a
    · exact adaptedEquiv_apply b _
    · exact adaptedEquiv_apply b _
  simpa only [LinearEquiv.coe_coe, hv] using b.left_span

theorem image_right (b : JointBasis U W) :
    (coordinateSpan (rightSet b)).map (adaptedEquiv b).toLinearMap = W := by
  classical
  have he : rightSet b = Set.range (Sum.elim (commonIndex b) (rightIndex b)) := by
    ext i
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
    · rintro ⟨a | a, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
  rw [he, map_coordinateSpan_range]
  have hv (i : Fin b.common ⊕ Fin b.right) :
      adaptedEquiv b (Pi.single ((Sum.elim (commonIndex b) (rightIndex b)) i) 1) =
        (Sum.elim (fun a => b.basis (Sum.inl (Sum.inl (Sum.inl a))))
          (fun a => b.basis (Sum.inl (Sum.inr a)))) i := by
    rcases i with a | a
    · exact adaptedEquiv_apply b _
    · exact adaptedEquiv_apply b _
  simpa only [LinearEquiv.coe_coe, hv] using b.right_span

end Papers.LowTotalDegree.BCSHalting.BinaryAdaptedCoordinates
