module
public import Papers.LowTotalDegree.BCSHalting.EJKassabovWordReversal
public import Papers.LowTotalDegree.BCSHalting.EJKassabovCutoffLimit
public import Papers.LowTotalDegree.BCSHalting.MatrixBlockTransport
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Tactic

/-! The upper rectangular translation group is transported to the
oppositely oriented rectangle by transpose, reversal of the free
coefficient words, and group inversion. -/
@[expose] public noncomputable section
namespace Papers.LowTotalDegree.BCSHalting.EJKassabovTransposeEquiv
open Matrix MulOpposite CorrectedCodeMatrixAction FiniteMatrixSpecialization
open MatrixBlockTransport EJKassabovWordReversal EJKassabovRectangularAction
open EJKassabovCutoffLimit

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def transposeOpp : Matrix P P (A X) ≃+* (Matrix P P (A X))ᵐᵒᵖ :=
  (reverseEquiv.mapMatrix).trans RingEquiv.mopMatrix

def transposeInv : (Matrix P P (A X))ˣ ≃* (Matrix P P (A X))ˣ :=
  ((Units.mapEquiv (transposeOpp (P := P) (X := X)).toMulEquiv).trans Units.opEquiv).trans
    (MulEquiv.inv' ((Matrix P P (A X))ˣ)).symm

theorem transposeInv_entry (a : (Matrix P P (A X))ˣ) (i j : P) :
    (transposeInv a).val i j = reverseWord (a.inv j i) :=
  rfl

theorem transposeInv_rootUnit (i j : P) (hij : i ≠ j) (a : A X) :
    transposeInv (transvectionUnit i j hij a) = transvectionUnit j i hij.symm (reverseWord a) := by
  apply Units.ext
  ext p q
  rw [transposeInv_entry]
  change reverseWord ((1 + Matrix.single i j (-a)) q p) =
    (1 + Matrix.single j i (reverseWord a)) p q
  rw [Matrix.add_apply, Matrix.add_apply, reverseWord_add, CharTwo.neg_eq]
  have ha : reverseWord ((1 : Matrix P P (A X)) q p) = (1 : Matrix P P (A X)) p q := by
    by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq, Ne.symm]
  rw [ha]
  by_cases hp : j = p <;> by_cases hq : i = q <;>
    simp [Matrix.single, hp, hq]

def reindexFlip (e : P ≃ Q) : (Matrix P P (A X))ˣ ≃* (Matrix Q Q (A X))ˣ :=
  (transposeInv (P := P) (X := X)).trans
    (Units.mapEquiv (Matrix.reindexRingEquiv (A X) e).toMulEquiv)

theorem reindexFlip_rootUnit (e : P ≃ Q) (i j : P) (hij : i ≠ j) (a : A X) :
    reindexFlip e (transvectionUnit i j hij a) =
      transvectionUnit (e j) (e i) (e.injective.ne hij.symm) (reverseWord a) := by
  change unitsReindex e (transposeInv (transvectionUnit i j hij a)) = _
  rw [transposeInv_rootUnit, unitsReindex_transvection]

theorem elementary_map_flip (e : P ≃ Q) :
    (elementary P (A X)).map (reindexFlip e).toMonoidHom = elementary Q (A X) := by
  unfold elementary
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨i, j, hij, a, rfl⟩, rfl⟩
    exact ⟨e j, e i, e.injective.ne hij.symm, reverseWord a, reindexFlip_rootUnit e i j hij a⟩
  · rintro ⟨i, j, hij, a, rfl⟩
    have hji : e.symm j ≠ e.symm i := e.symm.injective.ne hij.symm
    refine ⟨transvectionUnit (e.symm j) (e.symm i) hji (reverseWord a),
      ⟨e.symm j, e.symm i, hji, reverseWord a, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, reindexFlip_rootUnit, reverseWord_involutive]
    apply Units.ext
    simp only [transvectionUnit, Equiv.apply_symm_apply]

def flipElementary (e : P ≃ Q) : elementary P (A X) ≃* elementary Q (A X) :=
  ((reindexFlip e).subgroupMap (elementary P (A X))).trans
    (MulEquiv.subgroupCongr (elementary_map_flip e))

theorem flipElementary_root (e : P ≃ Q) (i j : P) (hij : i ≠ j) (a : A X) :
    flipElementary e (root i j hij a) =
      root (e j) (e i) (e.injective.ne hij.symm) (reverseWord a) :=
  Subtype.ext (reindexFlip_rootUnit e i j hij a)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def flip : EL I J X ≃* EL J I X :=
  flipElementary (Equiv.sumComm I J)

theorem flip_root (i j : I ⊕ J) (hij : i ≠ j) (a : A X) :
    flip (root i j hij a) =
      root ((Equiv.sumComm I J) j) ((Equiv.sumComm I J) i)
        ((Equiv.sumComm I J).injective.ne hij.symm) (reverseWord a) :=
  flipElementary_root _ i j hij a

theorem flip_upper_single (i : I) (j : J) (a : A X) :
    flip (upper (Matrix.single i j a)) = upper (Matrix.single j i (reverseWord a)) := by
  rw [upper_single, upper_single, flip_root]
  rfl

end Papers.LowTotalDegree.BCSHalting.EJKassabovTransposeEquiv
