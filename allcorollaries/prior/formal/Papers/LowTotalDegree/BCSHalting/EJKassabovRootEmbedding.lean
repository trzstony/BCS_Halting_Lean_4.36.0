module

public import Papers.LowTotalDegree.BCSHalting.EJKassabovRelativeBridge
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! Coordinate injections extend an elementary matrix by the identity on the
complement; the extension carries each transvection to the same root on its
new indices. This keeps the two-slot representations literal restrictions
of the original elementary representation. -/

@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovRootEmbedding

open CorrectedCodeMatrixAction MatrixBlockTransport
open FiniteMatrixSpecialization

variable {I J K R : Type} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [Ring R]

def padMatrix : Matrix I I R →* Matrix (I ⊕ K) (I ⊕ K) R where
  toFun A := Matrix.fromBlocks A 0 0 1
  map_one' := Matrix.fromBlocks_one
  map_mul' A B := by simp [Matrix.fromBlocks_multiply]

theorem pad_transvection (i j : I) (hij : i ≠ j) (a : R) :
    Units.map (padMatrix (K := K)) (transvectionUnit i j hij a) =
      transvectionUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) a := by
  apply Units.ext
  change Matrix.fromBlocks (1 + Matrix.single i j a) 0 0 (1 : Matrix K K R) =
    1 + Matrix.single (Sum.inl i) (Sum.inl j) a
  have hs : Matrix.fromBlocks (Matrix.single i j a) 0 0 (0 : Matrix K K R) =
      Matrix.single (Sum.inl i) (Sum.inl j) a := by
    ext x y
    cases x <;> cases y <;> simp [Matrix.single, Matrix.fromBlocks]
  rw [← hs, ← Matrix.fromBlocks_one]
  simpa only [add_zero] using
    (Matrix.fromBlocks_add (1 : Matrix I I R) (0 : Matrix I K R) (0 : Matrix K I R)
      (1 : Matrix K K R) (Matrix.single i j a) 0 0 0).symm

variable (e : I ↪ J)

def sumRangeCompl : I ⊕ {j : J // j ∉ Set.range e} ≃ J :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

omit [Fintype J] [DecidableEq I] in
theorem sumRangeCompl_inl (i : I) : sumRangeCompl e (Sum.inl i) = e i := rfl

def embedUnits : (Matrix I I R)ˣ →* (Matrix J J R)ˣ := by
  classical
  exact (unitsReindex (sumRangeCompl e)).comp (Units.map padMatrix)

theorem embedUnits_transvection (i j : I) (hij : i ≠ j) (a : R) :
    embedUnits e (transvectionUnit i j hij a) =
      transvectionUnit (e i) (e j) (e.injective.ne hij) a := by
  classical
  unfold embedUnits
  rw [MonoidHom.comp_apply, pad_transvection, unitsReindex_transvection]
  rfl

theorem embedded_elementary_le : (elementary I R).map (embedUnits e) ≤ elementary J R := by
  unfold elementary
  rw [MonoidHom.map_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_, ⟨i, j, hij, a, rfl⟩, rfl⟩
  rw [embedUnits_transvection]
  exact Subgroup.subset_closure ⟨e i, e j, e.injective.ne hij, a, rfl⟩

def embedElem : elementary I R →* elementary J R :=
  ((embedUnits e).comp (elementary I R).subtype).codRestrict _
    (fun g => embedded_elementary_le e ⟨g.val, g.property, rfl⟩)

theorem embedElem_root (i j : I) (hij : i ≠ j) (a : R) :
    embedElem e (root i j hij a) = root (e i) (e j) (e.injective.ne hij) a :=
  Subtype.ext (embedUnits_transvection e i j hij a)

end Papers.LowTotalDegree.BCSHalting.EJKassabovRootEmbedding
